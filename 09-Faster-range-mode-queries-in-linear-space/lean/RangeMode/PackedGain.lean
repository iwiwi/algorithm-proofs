module

public import RangeMode.PackedResult

@[expose] public section

namespace RangeMode.Packed

/-- Suppress both iterated logarithms at any fixed constant.
Written with a fixed bit length cutoff to avoid real powers. -/
theorem iterated {L K : Nat} (hl : 2^(18*K+8) ≤ L) :
    K*(L.log2+1)^2 ≤ L := by
  have hp : 0 < L := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hl
  have hj := (Nat.le_log2 (Nat.ne_of_gt hp)).mpr hl
  let u := L.log2/2
  have hu : 9*K+4 ≤ u := by unfold u; omega
  have h2 : u+u ≤ L.log2 := by unfold u; omega
  have h3 : L.log2+1 ≤ 3*u := by unfold u; omega
  have he := square_exponential u (by omega)
  calc
    _ ≤ K*(3*u)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
    _ = (9*K)*(u*u) := by rw [Nat.mul_pow,Nat.pow_two u]; rw [← Nat.mul_assoc,Nat.mul_comm K]
    _ ≤ (u*u)*(u*u) := Nat.mul_le_mul_right _ (Nat.le_trans (by omega)
      (Nat.le_mul_of_pos_right u (by omega : 0 < u)))
    _ ≤ 2^u*2^u := Nat.mul_le_mul he he
    _ ≤ L := by rw [← Nat.pow_add]; exact (Nat.le_log2 (Nat.ne_of_gt hp)).mp h2

/-- Uniform little-o improvement relative to sqrt(n/L).
For each fixed multiplier, the bound holds above a constant cutoff
for all array contents and all valid online queries. -/
theorem gain (M : Nat) {A : List Nat} (hn : 0 < A.length)
    (keys : ∀ x ∈ A, x < budget A.length)
    (hl : 2^(18*(M*2^54)+8) ≤ A.length.log2+1)
    {l r : Nat} (hlr : l < r) (hr : r ≤ A.length) :
    let n := A.length
    let ds := algorithm n
    let out := ds.ask (ds.build A) l r
    Exact A l r out.val ∧ M*out.time^2*(n.log2+1) ≤ n := by
  obtain ⟨_,_,_,_,_,_,_,q⟩ := improved hn keys
  obtain ⟨he,ht⟩ := q l r hlr hr
  let n := A.length
  let L := n.log2+1
  let ds := algorithm n
  let t := (ds.ask (ds.build A) l r).time
  refine ⟨he,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < L by unfold L; omega)
  calc
    _ = M*(t^2*L^2) := by rw [Nat.pow_two L]; dsimp [t,ds,L,n]; ac_rfl
    _ ≤ M*(2^54*n*(L.log2+1)^2) := Nat.mul_le_mul_left _ ht
    _ = n*(M*2^54*(L.log2+1)^2) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (iterated hl)

end RangeMode.Packed
