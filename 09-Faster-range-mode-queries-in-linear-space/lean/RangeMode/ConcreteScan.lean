module

public import RangeMode.ConcreteLift

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def Holds (b : Best) (r : Tape) := r 12 = b.key ∧ r 13 = b.freq

theorem scanned {A : List Nat} {m : Tape} (hm : Positions.Correct A (occ A.length m))
    {fwd : Bool} {x len z q : Nat} (hz : x+len = z) (hn : z ≤ A.length)
    (value : Nat → Nat) (hv : ∀ j, x ≤ j → j < z → value j ≤ A.length)
    (ht : ∀ j, x ≤ j → j < z → ∀ i, OccTest fwd (occ A.length m) q j i = true ↔ i < value j)
    {r b} (hr : ScanState A.length x z q b r) (hc : b.freq ≤ A.length) :
    let w := scan (occ A.length m).item (OccTest fwd (occ A.length m) q) A.length x len b
    ∃ u, Keep 12 r u ∧ Holds w.val u ∧
      Exec (cap A.length) (scanLoop fwd) r m u m w.time := by
  induction len generalizing x r b with
  | zero =>
    have h1 := hr.index
    have h2 := hr.stop
    rw [scan]
    exact ⟨r,Keep.self _ _,⟨hr.key,hr.count⟩,(last (by msimp <;> omega)).le (by dsimp; decide)⟩
  | succ len ih =>
    have h : x < z := by omega
    have hb := hv x (Nat.le_refl _) h
    have ht' := ht x (Nat.le_refl _) h
    have hf : value x ≤ b.freq + A.length := by omega
    obtain ⟨v,kv,sv,ev⟩ := lift_step hm h hn hb ht' hr hc hf
    have hp := (liftAt_spec ht' ((occ A.length m).item x) b hf).exact
    obtain ⟨u,ku,hu,eu⟩ := ih (x := x+1) (by omega)
      (fun j hj => hv j (by omega)) (fun j hj => ht j (by omega)) sv (by omega)
    rw [scan]
    exact ⟨u,kv.chain ku,hu,ev u _ eu⟩

theorem front_scan {A : List Nat} {m : Tape} (hm : Positions.Correct A (occ A.length m))
    {l u z : Nat} (hl : l ≤ u) (hu : u ≤ z) (hz : z ≤ A.length)
    {r b} (hr : ScanState A.length l u z b r) (hc : b.freq ≤ A.length) :
    let w := front (occ A.length m) A.length l u z b
    ∃ a, Keep 12 r a ∧ Holds w.val a ∧
      Exec (cap A.length) (scanLoop true) r m a m w.time :=
  scanned hm (fwd := true) (q := z) (Nat.add_sub_of_le hl) (by omega)
    (fun j => freq A j z (Positions.key A j))
    (fun _ _ _ => Nat.le_trans (slice_count_bound _ _ _) List.count_le_length)
    (fun _ _ _ => Positions.ahead_iff hm (by omega) hz) hr hc

theorem back_scan {A : List Nat} {m : Tape} (hm : Positions.Correct A (occ A.length m))
    {l v z : Nat} (hl : l ≤ v) (hv : v ≤ z) (hz : z ≤ A.length)
    {r b} (hr : ScanState A.length v z l b r) (hc : b.freq ≤ A.length) :
    let w := back (occ A.length m) A.length l v z b
    ∃ a, Keep 12 r a ∧ Holds w.val a ∧
      Exec (cap A.length) (scanLoop false) r m a m w.time :=
  scanned hm (fwd := false) (q := l) (Nat.add_sub_of_le hv) hz
    (fun j => freq A l (j+1) (Positions.key A j))
    (fun _ _ _ => Nat.le_trans (slice_count_bound _ _ _) List.count_le_length)
    (fun _ _ _ => Positions.behind_iff hm (by omega) (by omega)) hr hc

def bounds (x y q : Exp) := set 14 x ;;ₘ set 15 y ;;ₘ set 16 q

def loadBounds (r : Tape) (x y q : Nat) := put (put (put r 14 x) 15 y) 16 q

theorem loaded {r n x y q b} (hn : r 0 = n) (h : Holds b r) :
    ScanState n x y q b (loadBounds r x y q) :=
  ⟨hn,h.1,h.2,by simp [loadBounds,put],by simp [loadBounds,put],by simp [loadBounds,put]⟩

theorem load_keep (r x y q) : Keep 12 r (loadBounds r x y q) :=
  (((Keep.self _ _).edit 14 _).edit 15 _).edit 16 _

end RangeMode.Concrete
