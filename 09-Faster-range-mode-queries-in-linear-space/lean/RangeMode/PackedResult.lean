module

public import RangeMode.PackedCost
public import RangeMode.Baseline

@[expose] public section

/-! End-to-end bound on arbitrary input lengths, using the
linear-space benchmark for the finite initial range. -/
namespace RangeMode.Packed

theorem Scale.prep_sq {n : Nat} {z : Plan} (h : Scale n z) :
    (z.prepare n)^2 ≤ 2^48*n^3*(n.log2+1)^8 := by
  apply Nat.le_trans (Nat.pow_le_pow_left h.prep _)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,Nat.pow_two z.D,← h.flat,← Plan.N,← Nat.pow_mul (n.log2+1)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.high))
  rw [← Nat.pow_mul,show 2^48 = 2^(23*2)*4 by decide,Nat.pow_succ n 2,show 4*2 = 8 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem base_sq {n g x : Nat} (hl : (2^g)^2 ≤ 2*n*(n.log2+1))
    (hx : x ≤ 12000*(n*2^g)) : x^2 ≤ 2^48*n^3*(n.log2+1)^8 := by
  apply Nat.le_trans (Nat.pow_le_pow_left hx _)
  rw [Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl))
  calc
    _ = (12000^2*2)*n^3*(n.log2+1) := by rw [Nat.pow_succ n 2]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
      (Nat.le_self_pow (by decide) _)

theorem base_rate {n t : Nat} (hl : ¬ Large n)
    (ht : t^2*(n.log2+1) ≤ 8*22000^2*n) :
    t^2*(n.log2+1)^2 ≤ 2^54*n*((n.log2+1).log2+1)^2 := by
  rw [Nat.pow_two (n.log2+1),← Nat.mul_assoc]
  have he : n.log2+1 ≤ 2^20 := Nat.le_of_not_ge hl
  apply Nat.le_trans (Nat.mul_le_mul ht he)
  rw [Nat.mul_right_comm _ n]
  apply Nat.le_trans (Nat.mul_le_mul_right n (by decide : 8*22000^2*2^20 ≤ 2^54))
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

structure Index where
  cells : Nat
  words : Nat
  prep : Nat
  scratch : Nat
  build : List Nat → Nat → Nat
  ask : (Nat → Nat) → Nat → Nat → Work Nat

def full (n : Nat) (z : Plan) : Index where
  cells := z.body n
  words := z.words n
  prep := z.prepare n
  scratch := z.scratch
  build := z.image
  ask := fun img => z.query n (Linear.access img)

def base (n : Nat) : Index :=
  let L := n.log2+1
  let g := Linear.grid L
  let b := L-g
  ⟨Linear.body n g b L,Linear.words n g b L,Linear.prepare n g b L,Linear.scratch n g b L,
    fun A => Linear.image A g b L,fun img => Linear.query n g b L (Linear.access img)⟩

def algorithm (n : Nat) : Index :=
  if h : 2^20 ≤ n.log2+1 then full n (schedule n h) else base n

def Guarantees (A : List Nat) (ds : Index) :=
  let n := A.length
  let L := n.log2+1
  let img := ds.build A
  ds.cells ≤ ds.words ∧ ds.words ≤ 333*n ∧ ds.scratch ≤ 8192*n ∧
  ds.words+ds.scratch < budget n ∧
  ds.prep^2 ≤ 2^48*n^3*L^8 ∧
  (∀ i, img i < budget n) ∧ (∀ i, ds.cells ≤ i → img i = 0) ∧
  ∀ l r, l < r → r ≤ n →
    let out := ds.ask img l r
    Exact A l r out.val ∧ out.time^2*L^2 ≤ 2^54*n*(L.log2+1)^2

theorem full_spec {A : List Nat} {z : Plan} (h : Scale A.length z)
    (keys : ∀ x ∈ A, x < budget A.length) : Guarantees A (full A.length z) := by
  obtain ⟨hi,hz,hm⟩ := Plan.image_spec h.room h.low keys
  have hc : z.words A.length+z.scratch < budget A.length := by
    have := h.capacity; omega
  refine ⟨Nat.le_add_left _ _,h.space.1,h.space.2,hc,h.prep_sq,hi,hz,?_⟩
  intro l r hl hr
  obtain ⟨he,ht⟩ := Plan.query_spec h.low hm hl hr
  exact ⟨he,Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)) h.rate_sq⟩

theorem base_spec {A : List Nat} (hn : 0 < A.length) (hl : ¬ Large A.length)
    (keys : ∀ x ∈ A, x < budget A.length) : Guarantees A (base A.length) := by
  obtain ⟨hs,ha,hc,hp,hh,ht,hi,hz,hq⟩ := Linear.benchmark hn keys
  have hb := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc
  refine ⟨Nat.le_add_left _ _,Nat.le_trans hs (Nat.mul_le_mul_right _ (by decide)),
    Nat.le_trans ha (Nat.mul_le_mul_right _ (by decide)),hb,base_sq hh hp,hi,hz,?_⟩
  intro l r hlr hr
  obtain ⟨he,hw⟩ := hq l r hlr hr
  exact ⟨he,Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw _)) (base_rate hl ht)⟩

/-- One online index for every positive length and every array of
full-width keys. In particular no assumption on alphabet, multiplicity
or arrangement. The exponents and logs in Guarantees are integral. -/
theorem improved {A : List Nat} (hn : 0 < A.length)
    (keys : ∀ x ∈ A, x < budget A.length) : Guarantees A (algorithm A.length) := by
  rw [algorithm]
  split
  · rename_i h; exact full_spec (scale h) keys
  · rename_i h; exact base_spec hn h keys

end RangeMode.Packed
