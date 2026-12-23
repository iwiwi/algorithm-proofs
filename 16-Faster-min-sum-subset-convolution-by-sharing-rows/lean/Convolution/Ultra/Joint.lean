module

public import Convolution.Ultra.Rates

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! One fixed schedule, linear in the declared bit bound for all
precisions. Its actual high branch has the input-size exponent. -/

namespace MSSC
namespace Ultra

def choice := Schedule.test (.localRun packed) linearWitness

theorem branches :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), BlockFits n b f → BlockFits n b g →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (meter n b) choice
        (.pair (arrays n b f g) (.flag (decide (threshold n ≤ b))))
        (.pair (array h) (array w)) (a+1) ∧
      (meter n b+1)*a ≤ (n+2)^e*((b+1)*workRate n b) ∧
      32*a ≤ (n+2)^e*((b+1)*peak n b) := by
  obtain ⟨d,hd⟩ := packed_correct
  obtain ⟨l,hl⟩ := linear_correct
  refine ⟨max (5+d) (2*l),?_⟩
  intro n b f g hf hg
  by_cases hu : threshold n ≤ b
  · obtain ⟨h,w,a,hc,hw,ht,ha⟩ := hd n b f g hu hf hg
    have he := wide ha (Nat.le_max_left _ (2*l))
    refine ⟨h,w,a,hc,hw,?_,?_,?_⟩
    · rw [decide_eq_true hu]
      exact .yes (.localRun ht ht.space) (Nat.le_refl _)
    · simp only [meter,workRate,scale,hu,↓reduceIte,Nat.one_mul,Nat.zero_add]
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) he
    · simpa only [peak,scale,hu,↓reduceIte] using he
  · obtain ⟨h,w,a,hc,hw,ha,ht,hs,_⟩ := hl n b f g hf.1 hg.1 hf.2 hg.2
    refine ⟨h,w,a,hc,hw,?_,?_,?_⟩
    · rw [decide_eq_false hu]
      unfold meter
      rw [ite_eq_right hu]
      exact .no ha (Nat.le_refl _)
    · simp only [meter,workRate,scale,hu,↓reduceIte]
      exact enlarged l _ n b _ _ (Nat.le_trans (Nat.le_add_right ..) ht) hu (Nat.le_max_right ..)
    · simp only [peak,scale,hu,↓reduceIte]
      exact enlarged l _ n b _ _ (Nat.le_trans (Nat.le_add_right ..) hs) hu (Nat.le_max_right ..)

end Ultra

def precisionWitness : Schedule :=
  .seq (.localRun (.pair (.atom .copy) Ultra.gate.program)) Ultra.choice

open Ultra in
theorem precision_correct :
    ∃ e : Nat,
    ∀ (n b : Nat) (f g : List Int), f.length = 2^n → g.length = 2^n →
      (∀ v ∈ f, Int.natAbs v < 2^b) → (∀ v ∈ g, Int.natAbs v < 2^b) →
    ∃ (h w : List Int) (a : Nat),
      Convolution n f g h ∧ LeastWitness n f g h w ∧
      Allowance (meter n b) precisionWitness (arrays n b f g) (.pair (array h) (array w)) a ∧
      (meter n b+1)*a + 2*2^n*(n+b+2) ≤
        (n+2)^e*((b+1)*workRate n b) ∧
      32*a + 2*2^n*(n+b+2) ≤
        (n+2)^e*((b+1)*Ultra.peak n b) ∧
      (∀ fuel ≥ (meter n b+1)*a, dispatch fuel precisionWitness (arrays n b f g) =
        some (.pair (array h) (array w))) ∧
      ∀ y a', Allowance (meter n b) precisionWitness (arrays n b f g) y a' →
        y = .pair (array h) (array w) := by
  obtain ⟨d,hd⟩ := branches
  obtain ⟨e,he⟩ := gate_correct
  obtain ⟨k,hk⟩ := Ultra.total_bound d e
  refine ⟨k,?_⟩
  intro n b f g hf hg fu gu
  obtain ⟨h,w,a,hc,hw,ha,ht,hs⟩ := hd n b f g ⟨hf,fu⟩ ⟨hg,gu⟩
  have h₁ : Time (.atom .copy) (arrays n b f g) (arrays n b f g) 2 :=
    .atom .copy (Nat.le_refl _)
  have z := Run.pair h₁ (he n b f g ⟨hf,fu⟩ ⟨hg,gu⟩) (Nat.le_refl _)
  have g := Allowance.seq (.localRun z z.space) ha (Nat.le_refl _)
  exact ⟨_,_,_,hc,hw,g,
    hk n b a _ _ (cube_scale (by decide : 200000000 ≤ 280873500) n b) (time_scale n b) ht,
    hk n b a _ _ (cube_scale (by decide : 200000000 ≤ 257998900) n b) (space_scale n b) hs,
    fun _ hi => g.evaluates hi,fun _ _ h' => h'.unique g⟩

end MSSC
