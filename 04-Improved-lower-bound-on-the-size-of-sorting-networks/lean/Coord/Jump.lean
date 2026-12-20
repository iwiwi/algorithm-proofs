module

public import Coord.Change

/-! # Summable charge for one transition under the changed law -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

variable {S : Nat} {A B L U D F : Cell S} {b : Amount S}
variable {l : List (Fin S)} {z : Rat} {mint : Bank S}

def Jump (A B L U D F : Cell S) (mint : Bank S) : Prop :=
  ∃ b : Amount S, Extend A B L U D F b ∧ ∀ d : Change S,
    A.value d.law d.tax + B.value d.law d.tax ≤
      E d.law b + L.value d.law d.tax + U.value d.law d.tax +
      D.value d.law d.tax + F.value d.law d.tax + mint d.tax

theorem Jump.exchange (h : Jump A B L U D F mint) : Jump B A L U F D mint := by
  obtain ⟨b,he,hp⟩ := h
  refine ⟨b,?_,?_⟩
  · intro x m v p q hl hu hf hd
    obtain ⟨a,d,ha,hd',hl',hu',hz⟩ := he x m v q p hl hu hd hf
    refine ⟨d,a,hd',ha,hl'.trans (Bool.and_comm ..),hu'.trans (Bool.or_comm ..),?_⟩
    have eq : (a != d) = (d != a) := by cases d <;> cases a <;> rfl
    rw [eq] at hz; grind
  · intro d; have := hp d; grind

theorem Covers.charge (d : Change S) (hb : Bounded b 20)
    (hp : Covers A B L U D F b (restore d.law l) z) :
    Covers A B L U D F b d.law (z+sumListRat d.tax l) := by
  have hh := d.difference l (by decide : (0:Rat) ≤ 20) hb
  have h₁ := d.cell l A
  have h₂ := d.cell l B
  have h₃ := d.cell l L
  have h₄ := d.cell l U
  have h₅ := d.cell l D
  have h₆ := d.cell l F
  have h₇ := list_sum_nn d.weight_nn l
  have he : sumListRat d.tax l = 50000*sumListRat d.weight l := sumListRat_mul_left ..
  unfold Covers at hp ⊢
  rw [he]
  have h8 : ∀ a c : Rat, a.abs ≤ c → -c ≤ a ∧ a ≤ c := by
    intro a c h; unfold Rat.abs at h; grind
  obtain ⟨a₁,_⟩ := h8 _ _ h₁
  obtain ⟨a₂,_⟩ := h8 _ _ h₂
  obtain ⟨_,a₃⟩ := h8 _ _ h₃
  obtain ⟨_,a₄⟩ := h8 _ _ h₄
  obtain ⟨_,a₅⟩ := h8 _ _ h₅
  obtain ⟨_,a₆⟩ := h8 _ _ h₆
  obtain ⟨_,a₇⟩ := h8 _ _ hh
  grind

def Funds (A B L U D F : Cell S) (l : List (Fin S)) (z : Rat) (mint : Bank S) : Prop :=
  ∀ τ : Tax S, (∀ i, 0 ≤ τ i) →
    z + sumListRat τ l + L.reserve τ + U.reserve τ + D.reserve τ + F.reserve τ ≤
      A.reserve τ + B.reserve τ + mint τ

theorem Play.jump (h : Play A B L U D F l z) (hf : Funds A B L U D F l z mint) :
    Jump A B L U D F mint := by
  obtain ⟨b,he,hb,hp⟩ := h
  refine ⟨b,he,fun d => ?_⟩
  have h1 := Covers.charge d hb (hp (restore_prob d.isLaw l) (restore_uniform _ _))
  have h2 := hf d.tax d.tax_nn
  unfold Cell.value; unfold Covers at h1
  grind

end Coordinated
