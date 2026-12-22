module
public import Reach.WordTerm

@[expose] public section

/-! The prefix below the allocation pointer stores immutable pairs. Registers below the current expression are preserved. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}

def zero := 5
def one := 6
def ptr := 7
def first := 8

structure Good (w s lo : Nat) (M : Mem) : Prop where
  zeroed : M zero = 0
  unit : M one = 1
  regs : first ≤ lo
  floor : lo ≤ M ptr
  room : M ptr < s
  words : s ≤ 2^w

inductive Stored (lo : Nat) (M : Mem) : Nat → Data → Prop
  | atom {x : Nat} : Stored lo M x (.atom x)
  | pair {i : Nat} {x y : Data} : lo ≤ i → i+1 < M ptr → Stored lo M (M i) x → Stored lo M (M (i+1)) y →
      Stored lo M i (.pair x y)

structure Frame (lo a : Nat) (M N : Mem) : Prop where
  grow : M ptr ≤ N ptr
  fixed : ∀ j, j < M ptr → j ≠ ptr → j < a ∨ lo ≤ j → N j = M j

theorem Frame.refl (lo a : Nat) (M : Mem) : Frame lo a M M :=
  ⟨Nat.le_refl _,fun _ _ _ _ => rfl⟩

theorem Frame.seq (f : Frame lo a M N) (g : Frame lo a N Q) : Frame lo a M Q :=
  ⟨Nat.le_trans f.grow g.grow,fun j t k m => (g.fixed _ (Nat.lt_of_lt_of_le t f.grow) k m).trans
    (f.fixed j t k m)⟩

theorem Frame.lower (g : Frame lo b M N) (k : a ≤ b) : Frame lo a M N :=
  ⟨g.grow,fun _ t m n => g.fixed _ t m (n.imp_left (fun w => Nat.lt_of_lt_of_le w k))⟩

theorem Frame.keep (f : Frame lo a M N) (p : first ≤ b) (q : b < a) (l : a ≤ M ptr) :
    N b = M b :=
  f.fixed b (Nat.lt_of_lt_of_le q l) (Nat.ne_of_gt p) (.inl q)

theorem Stored.later (u : Stored lo M p x) (f : Frame lo a M N) (l : first ≤ lo) :
    Stored lo N p x := by
  induction u with
  | atom => exact .atom
  | @pair i x y h j _ _ k t =>
    have b : ptr < i := Nat.le_trans l h
    apply Stored.pair h (Nat.lt_of_lt_of_le j f.grow)
    · rwa [f.fixed _ (by omega) (by omega) (.inr h)]
    rwa [f.fixed _ j (by omega) (.inr (by omega))]

theorem put_eq (M : Mem) (a x : Nat) : put M a x a = x := ite_eq_left rfl

theorem put_ne (t : a ≠ b) (M : Mem) (x : Nat) : put M a x b = M b := ite_eq_right (Ne.symm t)

theorem Good.slot (g : Good w s lo M) (t : i < lo) : i < s :=
  Nat.lt_trans (Nat.lt_of_lt_of_le t g.floor) g.room

theorem Good.bound (g : Good w s lo M) (t : i < s) : i < 2^w :=
  Nat.lt_of_lt_of_le t g.words

theorem Good.update (g : Good w s lo M) (p : first ≤ i) (u : Nat) : Good w s lo (put M i u) := by
  have h : i ≠ ptr := Nat.ne_of_gt p
  have l : i ≠ zero := by unfold first at p; unfold zero; omega
  have r : i ≠ one := by unfold first at p; unfold one; omega
  exact ⟨(put_ne l M u).trans g.zeroed,(put_ne r M u).trans g.unit,g.regs,
    by rw [put_ne h]; exact g.floor,by rw [put_ne h]; exact g.room,g.words⟩

theorem changed (p : first ≤ i) (h : a ≤ i) (t : i < lo) (M : Mem) (u : Nat) :
    Frame lo a M (put M i u) := by
  have n : i ≠ ptr := Nat.ne_of_gt p
  refine ⟨by rw [put_ne n]; exact Nat.le_refl _,?_⟩
  intro j _ _ w
  exact put_ne (by omega) _ _

theorem move_ptr (p : first ≤ i) (M : Mem) (u : Nat) : put M i u ptr = M ptr :=
  put_ne (Nat.ne_of_gt p) _ _

end Reach.Word
