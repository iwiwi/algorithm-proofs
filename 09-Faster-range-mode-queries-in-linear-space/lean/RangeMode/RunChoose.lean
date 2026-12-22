module

public import RangeMode.RunSelect

@[expose] public section

namespace RangeMode.Run

def iterate (score : Nat → Nat) (h : Nat) : Nat → Nat
  | 0 => 1
  | r+1 =>
    let m := iterate score h r
    m * step score h m

theorem iterate_bounds (score : Nat → Nat) {h : Nat} (hh : 0 < h) (r : Nat) :
    h^r ≤ iterate score h r ∧ iterate score h r ≤ (2*h)^r := by
  induction r with
  | zero => simp [iterate]
  | succ r ih =>
    have he := step_range score hh (iterate score h r)
    rw [iterate,Nat.pow_succ,Nat.pow_succ]
    exact ⟨Nat.mul_le_mul ih.1 he.1,Nat.mul_le_mul ih.2 (Nat.le_of_lt he.2)⟩

theorem iterate_score {ds : List Nat} {k K h z : Nat} (hk : 0 < k) (hh : 0 < h)
    (hd : ∀ d ∈ ds, 0 < d ∧ constant k ^ (2^k) * d ≤ K^k)
    {score : Nat → Nat} (he : ∀ x, score x = hits x ds + z) (r : Nat) :
    h^r * hits (iterate score h r) ds ≤ K^r * ds.length := by
  induction r with
  | zero => simp only [iterate,Nat.pow_zero,Nat.one_mul]; exact hits_le _ _
  | succ r ih =>
    rw [iterate,Nat.pow_succ,Nat.pow_succ',Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (step_decrease hk hh hd he _))
    rw [Nat.mul_left_comm,← Nat.mul_assoc K (h^r),Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ih

theorem root {p r : Nat} (hp : 0 < p) (hr : 0 < r) :
    ∃ h, 0 < h ∧ p ≤ h^r ∧ h^r ≤ 2^r*p := by
  suffices ∀ s, 0 < s → p ≤ s^r → ∃ h, 0 < h ∧ p ≤ h^r ∧ h^r ≤ 2^r*p from
    this p hp (Nat.le_self_pow (Nat.ne_of_gt hr) _)
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    intro _ hu
    by_cases hs : s = 0
    · subst s
      refine ⟨1,by decide,hu,?_⟩
      rw [Nat.one_pow]; exact Nat.mul_pos (Nat.pow_pos (by decide)) hp
    · by_cases hb : p ≤ s^r
      · exact ih (by omega) hb
      · refine ⟨s+1,by omega,hu,?_⟩
        apply Nat.le_trans (Nat.pow_le_pow_left (show s+1 ≤ 2*s by omega) r)
        rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ (Nat.le_of_not_ge hb)

/-- r rounds, h candidates per round. For fixed r,k the divisor loss
K^r can be held to an arbitrarily small power by taking k large. -/
theorem selected_modulus {ds : List Nat} {k K h p z : Nat}
    (hk : 0 < k) (hh : 0 < h) (hd : ∀ d ∈ ds, 0 < d ∧ constant k ^ (2^k) * d ≤ K^k)
    {score : Nat → Nat} (he : ∀ x, score x = hits x ds + z) {r : Nat}
    (hl : p ≤ h^r) (hu : h^r ≤ 2^r*p) :
    let m := iterate score h r
    p ≤ m ∧ m ≤ 4^r*p ∧ p*hits m ds ≤ K^r*ds.length := by
  have hs := iterate_bounds score hh r
  refine ⟨Nat.le_trans hl hs.1,Nat.le_trans hs.2 ?_,
    Nat.le_trans (Nat.mul_le_mul_right _ hl) (iterate_score hk hh hd he r)⟩
  rw [Nat.mul_pow,show (4:Nat) = 2*2 by decide,Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hu

end RangeMode.Run
