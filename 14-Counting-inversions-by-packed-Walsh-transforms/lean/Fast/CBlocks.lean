module

public import Fast.CWave

@[expose] public section
namespace Fast.Cascade
open Mat
set_option synthInstance.maxSize 512

variable {F V X Y D I : Type} [Field F]

def cell (M : Mat F (V × X) (V × X)) (w v : V) : Mat F X X :=
  fun i j => M (w,i) (v,j)

omit [Field F] in
theorem cell_congr {M N : Mat F (V × X) (V × X)}
    (h : ∀ w v, cell M w v = cell N w v) : M = N := by
  funext ⟨w,i⟩ ⟨v,j⟩
  exact congrFun (congrFun (h w v) i) j

variable [Fintype V] [DecidableEq V] [Fintype X]

theorem cell_left (M : Mat F (V × X) (V × X)) (A : Mat F X X) (w v : V) :
    cell ((idm F V ⊠ A) ⊚ M) w v = A ⊚ cell M w v := by
  funext i j
  simp [cell,mul,Fintype.sum_prod_type,kron,idm,ite_mul]

theorem cell_right (M : Mat F (V × X) (V × X)) (A : Mat F X X) (w v : V) :
    cell (M ⊚ (idm F V ⊠ A)) w v = cell M w v ⊚ A := by
  funext i j
  simp [cell,mul,Fintype.sum_prod_type,kron,idm,ite_mul,mul_ite]

theorem cell_freq (E U : Mat F X X) (M : Mat F (V × X) (V × X)) (i j : V × X) :
    freq (idm F V ⊠ E) (idm F V ⊠ U) M i j =
      freq E U (cell M i.1 j.1) i.2 j.2 := by
  change cell (freq _ _ M) i.1 j.1 i.2 j.2 = _
  rw [freq,cell_right,cell_left]
  rfl

theorem spread {X : Type} [Fintype X] [DecidableEq X]
    {E M : Mat F X X} {e : X → F} (h : E ⊚ M = diag e ⊚ E) (Y : Type)
    [Fintype Y] [DecidableEq Y] :
    (idm F Y ⊠ E) ⊚ (idm F Y ⊠ M) =
      diag (fun y => e y.2) ⊚ (idm F Y ⊠ E) := by
  rw [mul_kron,h,← mul_kron]
  have he : idm F Y = diag (fun _ : Y => (1:F)) := rfl
  conv_lhs => lhs; rw [he,diag_kron]
  simp only [one_mul]

theorem spread_back {U E : Mat F X X} [DecidableEq X] (h : U ⊚ E = idm F X)
    (Y : Type) [Fintype Y] [DecidableEq Y] :
    (idm F Y ⊠ U) ⊚ (idm F Y ⊠ E) = idm F _ := by
  rw [mul_kron,h,id_mul,kron_id]

variable [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
variable [Fintype F] [DecidableEq X]

theorem single_comm (h2 : (2:F) ≠ 0)
    (M : Mat F (X × (D → Axis I)) (X × (D → Axis I)))
    (i j : X × (D → Axis I))
    (hm : freq (idm F X ⊠ power D (forward F I))
      (idm F X ⊠ power D (inverse F I)) M i j ≠ 0)
    (k : D) (hc : (idm F X ⊠ oneAxis k (axisH F I)) ⊚ M =
      M ⊚ (idm F X ⊠ oneAxis k (axisH F I))) :
    eigen (i.2 k) = eigen (j.2 k) := by
  have hu : power D (inverse F I) ⊚ power D (forward F I) = idm F _ := by
    rw [power,power,tensor_mul]
    simp only [inverse_forward h2,tensor_id]
  have hs := spread (spectral_one (forward_axis (I:=I) h2) k) X
  apply signs_inj h2
  apply mul_right_cancel₀ hm
  exact (freq_left hs M i j).symm.trans (by
    rw [hc,freq_right (spread_back hu X) hs,mul_comm])

variable {R W : Type} [Fintype R] [Fintype W]
  {T : Mat F R W} {l b c : ℕ}

/-- A separate exceptional set of coordinates may be used for every block. -/
theorem block_filter (h2 : (2:F) ≠ 0) (hf : Large F (2*l))
    (M : Mat F (V × X × (D → Axis I)) (V × X × (D → Axis I))) (C : D → Bool)
    (hs : ∀ w v, ∃ s : Finset D, s.card ≤ l ∧ ∀ k, C k = true → k ∉ s →
      (idm F X ⊠ oneAxis k (axisH F I)) ⊚ cell M w v =
        cell M w v ⊚ (idm F X ⊠ oneAxis k (axisH F I)))
    (bc : ∀ a : D → F, Encoded T (wave I a) b) (mc : Encoded T M c) :
    let H := idm F V ⊠ idm F X ⊠ partH C (axisH F I)
    Encoded T (H ⊚ M ⊚ H) (factorCost l b c) := by
  have hu : power D (inverse F I) ⊚ power D (forward F I) = idm F _ := by
    rw [power,power,tensor_mul]
    simp only [inverse_forward h2,tensor_id]
  have hb := wave_spectral (I:=I) h2 (weight F C)
  simp only [weight_sum] at hb
  refine bounded_conjugation h2 hf (spread_back (spread_back hu X) V)
    (fun x => maskBits C (fun k => eigen (x.2.2 k))) _
    (spread (spread hb X) V) (spread (spread (partial_spectral h2 C) X) V)
    ?_ (bc _).many.many mc
  intro i j hij
  obtain ⟨s,hn,h⟩ := hs i.1 j.1
  refine ⟨s,hn,fun k hk => ?_⟩
  cases e : C k
  · simp [maskBits,e]
  · rw [cell_freq] at hij
    simp [maskBits,e,single_comm h2 _ _ _ hij k (h k e hk)]

end Fast.Cascade
