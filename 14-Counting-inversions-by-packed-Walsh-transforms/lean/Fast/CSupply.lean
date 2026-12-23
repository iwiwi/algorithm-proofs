module

public import Fast.CBudget

@[expose] public section
namespace Fast.Cascade
open Mat

set_option synthInstance.maxSize 768

/-- Space, preparation and per-application guarantees for a collection of
spectator coordinates. Their number of binary address bits is e. -/
def Supply (F I J : Type) [Field F] [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (a c : ℕ) :=
  ∃ (R W : Type) (_ : Fintype R) (_ : Fintype W) (T : Mat F R W) (e : ℕ),
    Fintype.card R = 2^e ∧ e ≤ allowance a*(Fintype.card I+Fintype.card I+1) ∧
    Fintype.card R ≤ Fintype.card W ∧ Fintype.card W ≤ Fintype.card R*copies a ∧
    Readable T ∧ Mat.Costs T (Fintype.card W*(allowance a*c)) ∧
    ∀ b : J → F, Encoded T (wave I b) (waves a c)

variable {F I J : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {a c : ℕ}

theorem supply_base (hc : Rate (axisH F I) c) (h : a < 256)
    (hm : Fintype.card J ≤ 2^a) : Supply F I J a c := by
  refine ⟨Unit,Unit,inferInstance,inferInstance,idm F Unit,0,by simp,Nat.zero_le _,le_rfl,
    ?_,?_,?_,?_⟩
  · simp only [Fintype.card_unit,one_mul,copies]
    exact Nat.one_le_pow _ _ (by decide)
  · exact fun i => ⟨i,by simp⟩
  · exact ((Rate.idm _ _).more (Nat.zero_le (allowance a*c)))
  exact fun b => Encoded.plain ((wave_naive hc b).more (wave_base h hm c))

theorem axes_size (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] :
    Fintype.card (D → Axis I) = 2^(Fintype.card D*(Fintype.card I+Fintype.card I)) := by
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fun,ZMod.card,← pow_add,← pow_mul,mul_comm]

open Letters

theorem side_size (a : ℕ) (I : Type) [Fintype I] [DecidableEq I] :
    Fintype.card (Label 31 (symbols a) × (Option (Slot 31 (symbols a)) → Axis I)) =
      2^(a/8*31 + (31*symbols a+1)*(Fintype.card I+Fintype.card I)) := by
  obtain ⟨e1,_,_,e2⟩ := sizes 31 (symbols a) 0
  rw [Fintype.card_prod,e1,axes_size,Fintype.card_option,e2,symbols,← pow_mul,← pow_add]

theorem size_step {e i : ℕ} (h : 256 ≤ a) (he : e ≤ allowance (a/2)*(i+i+1)) :
    e+(a/8*31+(31*symbols a+1)*(i+i)) ≤ allowance a*(i+i+1) := by
  obtain ⟨h1,h2⟩ := extra h
  have ht := Nat.mul_le_mul_right (i+i) h1
  linear_combination (norm := (apply le_of_eq; ring)) he + ht + h2

theorem supply [Fintype F] [Nonempty J] (h2 : (2:F) ≠ 0) (hf : Large F (2^a))
    (hc : Rate (axisH F I) c) (hm : Fintype.card J ≤ 2^a) : Supply F I J a c := by
  induction a using Nat.strong_induction_on generalizing J with
  | ind a ih =>
    by_cases h : a < 256
    · exact supply_base hc h hm
    have ha : 256 ≤ a := by omega
    have he := extra ha
    let V := Label 31 (symbols a)
    let D := Option (Slot 31 (symbols a))
    have hd : Fintype.card D = 31*symbols a+1 := by simp [D,Slot]
    have hd' : Fintype.card D ≤ 2^(a/2) := by
      rw [hd]
      exact (Nat.le_add_left _ _).trans he.1
    have hl : a/2 < a := by omega
    obtain ⟨R,W,fr,fw,T,e,hr,hh,hw,hs,hrt,ct,hp⟩ :=
      ih _ hl (hf.mono (Nat.pow_le_pow_right (by decide) hl.le)) hd'
    let A := V × (D → Axis I)
    let Z := idm F V ⊠ power D (axisH F I)
    refine ⟨R × A,Bool × W × A,inferInstance,inferInstance,double T Z,
      e+(a/8*31+(31*symbols a+1)*(Fintype.card I+Fintype.card I)),
      ?_,size_step ha hh,?_,?_,double_read hrt Z,?_,?_⟩
    · rw [Fintype.card_prod,hr,show Fintype.card A = _ from side_size a I,← pow_add]
    · rw [Fintype.card_prod (α:=R) (β:=A),Fintype.card_prod (α:=Bool) (β:=W × A),
        Fintype.card_prod (α:=W) (β:=A),Fintype.card_bool]
      exact (Nat.mul_le_mul_right _ hw).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    · rw [Fintype.card_prod (α:=R) (β:=A),Fintype.card_prod (α:=Bool) (β:=W × A),
        Fintype.card_prod (α:=W) (β:=A),Fintype.card_bool]
      have h1 := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (Fintype.card A) hs)
      apply h1.trans
      exact (le_of_eq (by ring : 2*(Fintype.card R*copies (a/2)*Fintype.card A) =
        Fintype.card R*Fintype.card A*(2*copies (a/2)))).trans
          (Nat.mul_le_mul_left _ (copies_step (by omega)))
    · have hz : Rate Z (Fintype.card D*c) := by
        simpa [Z] using (Rate.idm F V).kron (Rate.power (I:=D) hc)
      apply (double_cost ct hz hw).more
      rw [hd,← Nat.add_mul]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he.1)
    intro b
    have hf1 : Large F 31 := hf.mono ((show 31 ≤ (2:ℕ)^5 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    have hf2 : Large F (symbols a) := hf.mono (Nat.pow_le_pow_right (by decide) (by omega))
    have hk := reduce_letters (l:=31) h2 hf1 hf2 (by decide)
      (show 0 < symbols a from Nat.pow_pos (by decide))
      (route_fit ha hm) hc hp b
    exact hk.more (wave_step ha hm c)

end Fast.Cascade
