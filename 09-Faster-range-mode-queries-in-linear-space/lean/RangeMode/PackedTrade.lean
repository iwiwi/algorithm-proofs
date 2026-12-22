module

public import RangeMode.PackedRectCost

@[expose] public section

namespace RangeMode.Packed.Rect

theorem Shape.tradeoff {n b : Nat} {z : Plan} (h : Shape n b z)
    {A : List Nat} (ha : A.length = n)
    (keys : ∀ x ∈ A, x < budget n) :
    let ds := full n z
    let img := ds.build A
    ds.cells ≤ ds.words ∧ ds.words*(2^b)^2*(L n)^2 ≤ 2^38*n^2*((L n).log2+1)^2 ∧
    ds.scratch ≤ 4096*n ∧ ds.words+ds.scratch < budget n ∧
    ds.prep*2^b ≤ 2^23*n^2*(L n)^3 ∧
    (∀ i, img i < budget n) ∧ (∀ i, ds.cells ≤ i → img i = 0) ∧
    ∀ l r, l < r → r ≤ n →
      let out := ds.ask img l r
      Exact A l r out.val ∧ out.time ≤ 8000*2^b := by
  subst n
  have hc := h.capacity
  have hm : z.Room (budget A.length) := by unfold Plan.Room; omega
  have hh : z.words A.length+z.scratch < budget A.length := by omega
  obtain ⟨hi,hz,hw⟩ := Plan.image_spec hm h.limits.1 keys
  refine ⟨Nat.le_add_left _ _,h.space.1,h.space.2,hh,h.prep,hi,hz,?_⟩
  intro l r hl hr
  obtain ⟨he,ht⟩ := Plan.query_spec h.limits.1 hw hl hr
  rw [← h.align]
  exact ⟨he,ht⟩

def last (n : Nat) := L n/2-v n

theorem size_range {n : Nat} (hl : 2^21 ≤ L n) :
    2*L n+1 ≤ 2^(last n) ∧ 2*(last n+v n) ≤ L n := by
  have hp : L n ≠ 0 := by omega
  have hv : v n ≤ (L n).log2 := by unfold v w; omega
  have ha : 21 ≤ (L n).log2 := (Nat.le_log2 hp).mpr hl
  have hb := square_exponential (L n).log2 (by omega)
  have hc := Nat.log2_self_le hp
  have hd := Nat.mul_le_mul_right (L n).log2 (by omega : 10 ≤ (L n).log2)
  have he : (L n).log2+2 ≤ last n ∧ 2*(last n+v n) ≤ L n := by unfold last; omega
  refine ⟨Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide) he.1),he.2⟩
  have hw : L n < 2^((L n).log2+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at hw
  rw [Nat.pow_add]
  omega

theorem legal_min {n b : Nat} (hl : 2^21 ≤ L n) (hb : 2*L n+1 ≤ 2^b) :
    Legal n (min b (last n)) := by
  have h := size_range hl
  refine ⟨hl,?_,by omega⟩
  by_cases he : b ≤ last n
  · rwa [Nat.min_eq_left he]
  · rw [Nat.min_eq_right (by omega)]
    exact h.1

theorem last_size {n : Nat} (p : Legal n (last n)) :
    (layout n (last n) p).words n ≤ 333*n := by
  let z := layout n (last n) p
  have hx : z.a = a n (last n) := rfl
  have hu : 2*z.a ≤ L n+1 := by rw [hx]; unfold a last; omega
  have hy : z.N ≤ 4*n := by
    rw [z.nb]
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide) hu)
    have hi := (choose p).limits.2.1
    rw [(choose p).grid] at hi
    rw [Nat.pow_succ]; omega
  have hn := (choose p).hn
  have ht := z.size n
  change z.words n ≤ _
  omega

end RangeMode.Packed.Rect
