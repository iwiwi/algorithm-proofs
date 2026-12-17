module

public import Sorting.Offer

@[expose] public section

/-!
# A deterministic strategy for any sufficiently large set of targets
-/

namespace Sorting.Tourney
noncomputable section

variable {J r j i : ℕ} {A : Band} {L b x T β θ : ℝ} {F : ℝ → ℝ} {pay : Span → ℝ}

theorem redeem_carry (h : Track A L b J j r i x) (hp : 0 < b) (hs : 4*b ≤ 1)
    (ht : b*(size J:ℝ) ≤ 1/2) (hc : Supports J pay L b F) (hf : TestFn F T) :
    Redeem pay j A (b*size j*carry j r i x F) := by
  induction j generalizing A r i x with
  | zero =>
    rw [carry,mul_zero]
    exact redeem_zero hc.nn _ _
  | succ j ih =>
    rcases j with _|j
    · exact redeem_base h hp hs hc hf
    · let E := b*(size (j+2):ℝ)
      let y := x * inc r i (j+1)
      let R k := (carry (j+1) r i x F + carry (j+1) (j+1) k y F)/2
      let G k := if Good (j+1) k then E*R k else 0
      have hu : In01 y := h.unit.mul ((inc_mem r i (j+1)).unit h.rank.lt)
      have he : E = 2*b*size (j+1) := by
        unfold E
        rw [size_succ (j+1),Nat.cast_mul,Nat.cast_ofNat];ring
      have hr (k) (hk : Good (j+1) k) : In01 (R k) := by
        have h₁ := carry_unit hf h.rank h.unit (j+1)
        have h₂ := carry_unit hf hk hu (j+1)
        unfold R
        exact ⟨by linarith only [h₁.1,h₂.1],by linarith only [h₁.2,h₂.2]⟩
      have hg : Reward (bins (j+1)) G E :=
        priced_valid hr (mul_nonneg hp.le (Nat.cast_nonneg _))
          ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (size_mono h.height)) hp.le).trans ht)
      rw [Redeem]
      refine ⟨G,E,hg,?_,?_⟩
      · rw [carry]
        exact (priced_mean (j+1) R E).symm.le
      · intro k _ B D hh
        by_cases hk : Good (j+1) k
        · obtain ⟨rfl,hD⟩ := h.split hp hs hg he.le (Nat.succ_pos _) hk hh
          refine ⟨_,_,ih (h.down hp),ih hD,?_⟩
          rw [show G k = E*R k from ite_eq_left hk,he]
          unfold R y
          exact le_of_eq (by ring)
        · exact ⟨0,0,redeem_zero hc.nn _ _,redeem_zero hc.nn _ _,by simp [G,hk]⟩

theorem root_value (hL : 0 < L) (hp : 0 < b) (hs : 4*b ≤ 1)
    (ht : b*(size J:ℝ) ≤ 1/2) (hc : Supports J pay L b F) (hf : TestFn F T) :
    RootReward pay L J (b*size J*value J F 1) := by
  let E := b*(size J:ℝ)
  let R i := carry J J i 1 F
  let G i := if Good J i then E*R i else 0
  have hg : Reward (bins J) G E :=
    priced_valid (fun i hi => carry_unit hf hi InOne _) (mul_nonneg hp.le (Nat.cast_nonneg _)) ht
  refine ⟨G,E,hg,(priced_mean J R E).symm.le,?_⟩
  intro i _ A ha
  unfold G
  split
  next hi =>
    apply redeem_carry _ hp hs ht hc hf
    refine ⟨hi,InOne,le_rfl,le_rfl,G,E,L,hg,?_,hL,le_rfl,?_,ha⟩
    · unfold E
      linarith only [mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) (size J))]
    · simp
  next => exact redeem_zero hc.nn _ _

variable {Ω I Q : Type} [DecidableEq I] {f : Ω → Q → Bool} {P : Ω → Prop}
  {g : I → Ω → ℝ} {u : Finset I}

theorem targeted {fresh : Bool} (c : Oracle f P g) (hcard : u.card = size J)
    (hw : ∀ ω, P ω → ∀ i ∈ u, 0 ≤ g i ω ∧ g i ω ≤ L) (hs : Small L θ b β)
    (hj : 0 < J) (ht : b*(size J:ℝ) ≤ 1/2) (hc : Supports J pay L b F)
    (hf : TestFn F T) (hl : T ≤ (size (8*J):ℝ)) (hv : Plentiful F fresh) :
    Earn f P g u pay L β θ L (gross L β θ b J - b*size J*credit fresh) := by
  have hsmall : 4*b ≤ 1 := by
    have hh : (2:ℝ) ≤ size J := by
      simpa [size] using (Nat.cast_le (α := ℝ)).mpr (size_mono (show 1 ≤ J from hj))
    linarith only [ht,mul_le_mul_of_nonneg_left hh hs.bp.le]
  have h := root_value hs.lp hs.bp hsmall ht hc hf
  apply (tournament c hcard hw hs h).mono (fun _ h => h) le_rfl
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (nominal hj hf hl hv)
    (mul_nonneg hs.bp.le (Nat.cast_nonneg _))) _

end
end Sorting.Tourney
