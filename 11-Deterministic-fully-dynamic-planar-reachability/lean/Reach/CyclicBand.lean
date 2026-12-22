module
public import Reach.CyclicRank

@[expose] public section

/-! A swap of two departures splits the cycle into the corresponding half-open intervals. Both implications allow gaps in the numerical ranks. -/
namespace Reach.Chords
open Wagner Flux Tape
variable {X Y : Type} {a b c d x y z : X} {f g : X → X}
  {s t u : Rig X}

variable {k : X → Nat}

def band (k : X → Nat) (a b x : X) :=
  k a < k x ∧ k x ≤ k b ∨ k b < k x ∧ k x ≤ k a

theorem band_swap : band k a b x ↔ band k b a x := or_comm

theorem next_lt (d : Next k x y) (t : k x < k a) : k x < k y ∧ k y ≤ k a := by
  rcases d with h|h
  · exact ⟨h.1,h.2 _ t⟩
  exact False.elim (Nat.not_lt_of_le (h.1 _) t)

theorem band_after (q : Linear f k) (t : k a < k b) (x : X) :
    band k a b (f x) ↔ k a ≤ k x ∧ k x < k b := by
  unfold band
  by_cases h : k x < k a
  · have := next_lt (q.next x) h; omega
  by_cases g : k x < k b
  · have := next_lt (q.next x) g; omega
  rcases q.next x with p|p
  · have := p.1; omega
  have := p.2 a; omega

theorem band_kept (q : Linear f k) (t : k a < k b) (x : X) :
    band k a b (twist f a b x) ↔ band k a b x := by
  rw [twist,band_after q t]
  by_cases h : x=a
  · rw [h,trade_left]; unfold band; omega
  by_cases w : x=b
  · rw [w,trade_right]; unfold band; omega
  have i : k x ≠ k a := mt q.inj h
  have j : k x ≠ k b := mt q.inj w
  rw [trade_else h w]; unfold band; omega

theorem band_const (q : Linear f k) (n : a ≠ b) (p : Orbit (twist f a b) x y) :
    band k a b x ↔ band k a b y := by
  suffices m : ∀ z, band k a b (twist f a b z) ↔ band k a b z from
    Iff.of_eq (orbit_const (k:=band k a b) (fun _ => propext (m _)) p)
  intro z
  rcases Nat.lt_or_ge (k a) (k b) with h|h
  · exact band_kept q h z
  rw [band_swap,band_swap (x:=z),twin_twist]
  exact band_kept q (Nat.lt_of_le_of_ne h (mt q.inj (Ne.symm n))) z

theorem cut_iff [Listed X] (p : Inject f) (q : Linear f k) (n : a≠b) :
    Orbit (twist f a b) x y ↔ (band k a b x ↔ band k a b y) := by
  refine ⟨band_const q n,?_⟩
  intro h
  have d : ¬(band k a b a ↔ band k a b b) := by
    have := mt q.inj n
    unfold band; omega
  rcases recut p (q.one a b) n (q.one x y) with w|⟨l,r⟩|⟨l,r⟩
  · exact w
  · exact False.elim (d (((band_const q n l).symm.trans h).trans (band_const q n r)))
  exact False.elim (d (((band_const q n r).symm.trans h.symm).trans (band_const q n l)))

end Reach.Chords
