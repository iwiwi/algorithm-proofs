module

public import Fast.CPredict

@[expose] public section
namespace Fast.Cascade
open Mat

set_option synthInstance.maxSize 512

def coreRate (m q c : ℕ) := 7*q + 6*(c+2) + 6*m + 17

theorem repair_price {m r : ℕ} (hm : m ≤ r) (hr : m*m ≤ r) (x q c : ℕ) :
    repairCost r m x (m*(c+2)) (r*(x*q)) ≤ r*x*coreRate m q c := by
  unfold repairCost coreRate
  linear_combination (norm := (apply le_of_eq; ring))
    6*x*(c+2)*hr + 10*x*hm + 2*x*hr

variable {F R W I J : Type} [Field F] [Fintype F] [Fintype R] [DecidableEq R]
  [Fintype W] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Nonempty J] {r k z c p d u : ℕ} {T : Mat F R W}

theorem complete (h2 : (2:F) ≠ 0) (hf : Large F r)
    (hr : Fintype.card J ≤ r) (hr' : Fintype.card J * Fintype.card J ≤ r)
    (hk : 0 < k) (hs : 2*Fintype.card J ≤ k*k) (hz : 16*r ≤ 2^z)
    (h1 : Rate (walsh F I) c)
    (hp : Fintype.card W ≤ Fintype.card R*p) (h : Readable T)
    (ht : Mat.Costs T (Fintype.card W*d)) (hc : ∀ b : J → F, Encoded T (wave I b) u) :
    Cost (rows (R:=Fin r × R) (power J (axisH F I)))
      (Fintype.card ((Fin r × R) × (J → Axis I)) *
        coreRate (Fintype.card J) (guessRate p (k*z) d u) c) := by
  let E := idm F R ⊠ power J (forward F I)
  let U := idm F R ⊠ power J (inverse F I)
  let M := idm F R ⊠ power J (axisH F I)
  have hE : Rate E (Fintype.card J*(c+2)) := by
    rw [← Nat.zero_add (Fintype.card J*_)]
    exact (Rate.idm F R).kron ((forward_rate h1).more (Nat.le_succ _)).power
  have hU : Rate U (Fintype.card J*(c+2)) := by
    rw [← Nat.zero_add (Fintype.card J*_)]
    exact (Rate.idm F R).kron (inverse_rate h1).power
  have hu : U ⊚ E = idm F _ := by
    apply spread_back
    rw [power,power,tensor_mul]
    simp only [inverse_forward h2,tensor_id]
  have hM : E ⊚ M = diag (fun i => chi F (∑ j, signature i j)) ⊚ E := by
    simp only [signature,chi_sum]
    exact spread (spectral_power (forward_axis h2)) R
  obtain ⟨b,hb⟩ := shifts (lt_of_lt_of_le Fintype.card_pos hr) hk hs hz
  choose P a hcost hspec hnear using fun i =>
    guess h2 (hf.mono hr) hp h ht hc (k*z) (b i)
  have hw := Cost.vary hcost
  rw [Fintype.card_fin] at hw
  have he := repair h2 hf hE hU hu M _ (fun _ => chi_sq _) hM
    _ (fun t => a t.1 t.2) hw
    (fun x t => hspec t.1 (fun i => x (t.1,i)) t.2)
    (fun i => exceptions (k*z) b (signature i)) (fun i => hb (signature i))
    (fun j i hj => hnear j i (by
      by_contra hn
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)))
  apply stack_flat
  apply he.more
  rw [← Fintype.card_prod]
  exact repair_price hr hr' _ _ _

end Fast.Cascade
