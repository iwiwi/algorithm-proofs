module

public import Fast.CEval

@[expose] public section
namespace Fast.Cascade
open Mat

set_option synthInstance.maxSize 512

variable {F R W I J : Type} [Field F] [Fintype R] [DecidableEq R] [Fintype W]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {T : Mat F R W} {p c d : ℕ}

def guessRate (p g d c : ℕ) := p * (d+(2*g+1)*(c+2)+1) + 1

noncomputable def signature (u : R × (J → Axis I)) : Bits J :=
  fun j => eigen (u.2 j)

/-- Pay for preparing and reading every view once per polynomial evaluation. -/
theorem guess (h2 : (2:F) ≠ 0) (hf : Large F (Fintype.card J))
    (hp : Fintype.card W ≤ Fintype.card R*p) (h : Readable T)
    (ht : Mat.Costs T (Fintype.card W*d)) (hc : ∀ b : J → F, Encoded T (wave I b) c)
    (g : ℕ) (r : Bits J) :
    ∃ P a, Cost P (Fintype.card (R × (J → Axis I))*guessRate p g d c) ∧
      Spectral (idm F R ⊠ power J (forward F I)) P a ∧
      ∀ i, Near (Fintype.card J) g (ones (signature i + r)) →
        a i = chi F (∑ j, signature i j) := by
  let b (j : J) := chi F (r j)
  let y (i : J → Axis I) := (Fintype.card J:F)-2*↑(ones ((fun j => eigen (i j)) + r))
  have he : power J (forward F I) ⊚ wave I b = diag y ⊚ power J (forward F I) := by
    rw [wave_spectral h2]
    have eq (i : J → Axis I) : (∑ j, b j * chi F (eigen (i j))) = y i := by
      simp only [b,← chi_add,add_comm (r _)]
      exact sum_signs _
    simp only [eq]
  obtain ⟨f,hf',hw⟩ := on_window h2 hf g
  obtain ⟨N,hn,en⟩ := nested he (hc b) hf'
  have hN : Spectral (idm F R ⊠ power J (forward F I)) (rows (R:=R) N)
      (fun i => f (y i.2)) := by
    have h' : (rows (R:=R) N) = act (idm F R ⊠ N) := by
      funext x i
      rw [act_kron,act_id]
      rfl
    rw [h']
    intro x i
    rw [← act_mul,spread en R,act_mul,act_diag]
  let z := chi F (∑ j, r j)
  refine ⟨_,_,((decode_cost hn h ht).scalar (fun _ => z)).more ?_,spectral_scale hN z,?_⟩
  · rw [guessRate,mul_add _ _ 1,mul_one]
    apply Nat.add_le_add_right
    have hm := Nat.mul_le_mul_right (c+2) (window_size (Fintype.card J) g)
    rw [Fintype.card_prod,Fintype.card_prod]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ hp) (Nat.add_le_add_left
      (Nat.add_le_add_right hm 1) d)).trans (le_of_eq (by ring))
  intro i hi
  have eq : f (y i.2) = chi F (↑(ones (signature i+r) : ℕ) : Bit) := hw _ (ones_le _) hi
  rw [eq,← sum_bit,Pi.add_def,Finset.sum_add_distrib]
  unfold z
  rw [← chi_add,add_left_comm,bit_twice,add_zero]

end Fast.Cascade
