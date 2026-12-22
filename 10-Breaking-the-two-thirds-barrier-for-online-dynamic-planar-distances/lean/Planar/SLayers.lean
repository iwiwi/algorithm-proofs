module
public import Planar.SPreserve

@[expose] public section

namespace Planar.RExtension
open QCircuit QCircuit.Layout
variable {V D F : Type} {A : Layout V D} {face : D → F} {h n f pad cap : Nat}

def enlarge (pad h : Nat) : Nat → Nat
  | 0 => pad
  | i+1 => enlarge pad h i * radix (enlarge pad h i) h

variable (c : A.Code pad cap) (h : Nat) (r : Nat → Sign A)
def stack : ∀ t, A.Code (enlarge pad h t) cap
  | 0 => c
  | i+1 => grow (stack i) h (r i)

def rewind (pad h : Nat) : Nat → Nat → Nat → Nat
  | 0,_,z => z
  | i+1,j,z => if i < j then z else rewind pad h i j (remove (enlarge pad h i) h z)

theorem enlarge_step (pad h i) :
    enlarge pad h (i+1) = enlarge pad h i * radix (enlarge pad h i) h := rfl

theorem stack_step (i) : stack c h r (i+1) = grow (stack c h r i) h (r i) := rfl

theorem rewind_diag (pad h i z) : rewind pad h i i z = z := by
  cases i with
  | zero => rfl
  | succ i => rw [rewind,ite_eq_left (Nat.lt_succ_self _)]

end Planar.RExtension

namespace Planar.SCPU.Pane
open QPiece QCircuit QCircuit.Layout RExtension
variable (b : Pane) (r : Nat → Sign b.p.A) (n : Nat) {i : Nat} (x y : b.p.V)

def tower : Pane := ⟨b.p,b.a,enlarge b.pad b.p.h n,b.cap,stack b.c b.p.h r n,b.w⟩

theorem undo (a : i ≤ n) :
    rewind b.pad b.p.h n i ((b.tower r n).cost x y) = (b.tower r i).cost x y := by
  induction n with
  | zero => have : i = 0 := by omega
            subst i;rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le a with q|q
    · subst i;exact rewind_diag ..
    rw [rewind,ite_eq_right (by omega)]
    have e : remove (enlarge b.pad b.p.h n) b.p.h ((b.tower r (n+1)).cost x y) =
        (b.tower r n).cost x y :=
      unlift (r n) (stack b.c b.p.h r n) b.p.G (b.p.correct _) (b.p.correct _) _ _
    rw [e];exact ih (by omega)

theorem undo_all : rewind b.pad b.p.h n 0 ((b.tower r n).cost x y) = b.cost x y :=
  b.undo r n x y (Nat.zero_le _)

theorem field_eq (s : Sign b.p.A) :
    path (b.tower r n).model s x y = path b.model s x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact Eq.trans (field_unchanged (r n) (stack b.c b.p.h r n) b.p.G
      (b.p.correct _) (b.p.correct _) s x y) ih

theorem retrieve (h : i < n) :
    digit (enlarge b.pad b.p.h i) b.p.h
      (rewind b.pad b.p.h n i ((b.tower r n).cost x y))
      (rewind b.pad b.p.h n (i+1) ((b.tower r n).cost x y)) = path b.model (r i) x y := by
  rw [b.undo r n x y (Nat.le_of_lt h),b.undo r n x y h]
  exact Eq.trans (RExtension.read (r i) (stack b.c b.p.h r i) b.w b.p.G
    (b.p.correct _) (b.p.correct _) _ _) (b.field_eq r i x y _)

theorem reconstruct (h : i < n) :
    ((radix b.pad b.p.h:Int)*↑(rewind b.pad b.p.h n 0 ((b.tower r n).cost x y)) +
     (b.pad:Int)*digit (enlarge b.pad b.p.h i) b.p.h
      (rewind b.pad b.p.h n i ((b.tower r n).cost x y))
      (rewind b.pad b.p.h n (i+1) ((b.tower r n).cost x y))).toNat =
      b.p.distance ((grow b.c b.p.h (r i)).weight b.w) x y := by
  rw [b.undo_all,b.retrieve r n x y h]
  have z : ↑(b.p.distance ((grow b.c b.p.h (r i)).weight b.w) x y) =
      (radix b.pad b.p.h:Int)*↑(b.cost x y) + (b.pad:Int)*path b.model (r i) x y :=
    extended (r i) b.c b.w b.p.G (b.p.correct _) (b.p.correct _) x y
  rw [←z,Int.toNat_natCast]

end Planar.SCPU.Pane
