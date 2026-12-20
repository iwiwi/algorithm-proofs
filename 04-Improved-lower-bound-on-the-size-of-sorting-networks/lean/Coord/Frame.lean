module

public import Coord.Reach

/-! # Extending all legal boundary assignments across a gate -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

variable {n S : Nat} {net : Net n} {r : List (Live n S)}
variable {c : CE n} {p q : Fin n} {A B L U D F : Cell S}
variable {o : Bool} {x : World S} {y z : Bits n} {bank : Bank S}
variable {b b' : Change S → Rat}

/-- Write the two selected preimages. Reflection exchanges the two
output positions, but does not exchange the input blocks. -/
theorem gate_input (hd : c.lo ≠ c.hi) {a b : Bool}
    (hl : sign o (y (left c o)) = (a && b))
    (hu : sign o (y (right c o)) = (a || b)) :
    ∃ z : Bits n, c.applyBool z = y ∧ z c.lo = sign o a ∧ z c.hi = sign o b ∧
      (∀ i, Away c i → z i = y i) ∧ (z c.lo != z c.hi) = (a != b) := by
  let z : Bits n := fun i => if i=c.lo then sign o a else if i=c.hi then sign o b else y i
  have e₁ : z c.lo = sign o a := by simp [z]
  have e₂ : z c.hi = sign o b := by simp [z,Ne.symm hd]
  have h : ∀ i, Away c i → z i = y i := fun i hi => by simp [z,hi.1,hi.2]
  refine ⟨z,?_,e₁,e₂,h,?_⟩
  · have eq : ((sign o a && sign o b) = y c.lo) ∧ ((sign o a || sign o b) = y c.hi) := by
      cases o <;> cases a <;> cases b <;> simp [left,right,orient,sign] at * <;> grind
    funext i
    by_cases h₁ : i=c.lo
    · simp only [CE.applyBool,h₁,e₁,e₂,↓reduceIte,eq.1]
    by_cases h₂ : i=c.hi
    · simp only [CE.applyBool,h₂,Ne.symm hd,e₁,e₂,↓reduceIte,eq.2]
    · simp only [CE.applyBool,h₁,h₂,↓reduceIte,h i ⟨h₁,h₂⟩]
  · rw [e₁,e₂]; cases o <;> cases a <;> cases b <;> rfl

theorem Cell.post {w : Fin n} (ha : (A.reflect o).ok x (y w) (y p)) :
    A.ok x (sign o (y w)) (sign o (y p)) ∧
    A.debt (sign o (y w)) (sign o (y p)) = (A.reflect o).debt (y w) (y p) := by
  have e₁ := (A.reflect o).reflect_ok x o (y w) (y p)
  have e₂ := (A.reflect o).reflect_debt o (y w) (y p)
  rw [Cell.reflect_twice] at e₁ e₂
  exact ⟨e₁.mpr ha,e₂⟩

theorem Cell.pre {w : Fin n} {a : Bool}
    (ha : (A.reflect o).ok x a (sign o (y p))) (hw : z w = sign o a)
    (hp : ∀ h, A.face = .pair h → z p = y p) :
    A.ok x (z w) (z p) ∧ (A.reflect o).debt a (sign o (y p)) = A.debt (z w) (z p) := by
  have h₀ : A.ok x (z w) (y p) := by
    apply (A.reflect_ok x o _ _).mp
    rwa [hw,sign_sign]
  have h₁ := A.reflect_debt o (z w) (y p)
  rw [hw,sign_sign,← hw] at h₁
  cases A with
  | pair h => rw [hp h rfl]; exact ⟨h₀,h₁⟩
  | _ => exact ⟨h₀,h₁⟩

def newLive (c : CE n) (o : Bool) (p q : Fin n) (L U D F : Cell S) (r : List (Live n S)) :=
  (⟨left c o,right c o,L.reflect o⟩ :: ⟨right c o,left c o,U.reflect o⟩ ::
   ⟨p,p,D.reflect o⟩ :: ⟨q,q,F.reflect o⟩ :: r : List (Live n S))

theorem Extend.frame {v : Amount S}
    (hc : Clear c p q A.face B.face (footprint r))
    (he : Extend (A.reflect o) (B.reflect o) L U D F v)
    (hy : Legal (newLive c o p q L U D F r) x y) :
    ∃ z : Bits n, c.applyBool z = y ∧ Legal (⟨c.lo,p,A⟩::⟨c.hi,q,B⟩::r) x z ∧
      v x + dues (newLive c o p q L U D F r) y ≤
        indBool (z c.lo != z c.hi) + dues (⟨c.lo,p,A⟩::⟨c.hi,q,B⟩::r) z := by
  simp only [newLive,legal_cons] at hy
  obtain ⟨hl,hu,hp,hq,ht⟩ := hy
  obtain ⟨h₁,e₁⟩ := Cell.post hl
  obtain ⟨h₂,e₂⟩ := Cell.post hu
  obtain ⟨h₃,e₃⟩ := Cell.post hp
  obtain ⟨h₄,e₄⟩ := Cell.post hq
  obtain ⟨a,b,ha,hb,el,eu,hv⟩ := he x _ _ _ _ h₁ h₂ h₃ h₄
  obtain ⟨z,hz,ea,eb,hw,ed⟩ := gate_input hc.diff el eu
  obtain ⟨h₅,e₅⟩ := Cell.pre ha ea (fun h e => hw _ (hc.p_free h e))
  obtain ⟨h₆,e₆⟩ := Cell.pre hb eb (fun h e => hw _ (hc.q_free h e))
  obtain ⟨h₇,e₇⟩ := ht.change (fun i hi => hw i (hc.rest i hi))
  refine ⟨z,hz,legal_cons.mpr ⟨h₅,legal_cons.mpr ⟨h₆,h₇⟩⟩,?_⟩
  rw [e₁,e₂,e₃,e₄,e₅,e₆] at hv
  simp only [newLive,dues_cons,e₇,ed]
  grind

theorem Reach.advance (hr : Reach net (⟨c.lo,p,A⟩::⟨c.hi,q,B⟩::r) b)
    (hc : Clear c p q A.face B.face (footprint r))
    (hj : Jump (A.reflect o) (B.reflect o) L U D F bank)
    (hs : ∀ d, b' d = b d + bank d.tax) :
    Reach (net++[c]) (newLive c o p q L U D F r) b' := by
  obtain ⟨book,h₁,h₂⟩ := hr
  obtain ⟨v,he,hv⟩ := hj
  refine ⟨fun x => book x + v x,fun x y hy => ?_,fun d => ?_⟩
  · obtain ⟨z,ez,hz,h⟩ := Extend.frame hc he hy
    obtain ⟨u,eu,hu⟩ := h₁ x z hz
    refine ⟨u,by rw [snoc_apply,eu,ez],?_⟩
    rw [snoc_cost,eu]; grind
  · have h₀ := h₂ d
    have h₃ := hv d
    simp only [newLive,capital_cons,Cell.reflect_value _ d.isLaw,E,expProd_add,hs] at h₀ h₃ ⊢
    grind

/-- A second comparison within a pair is free to ignore in the account. -/
theorem Reach.siblings (h : Bool) (hr : Reach net (⟨c.lo,c.hi,.pair h⟩::r) b)
    (hd : c.lo ≠ c.hi) (ht : ∀ w ∈ footprint r, Away c w) :
    Reach (net++[c]) (⟨c.lo,c.hi,.pair false⟩::r) b := by
  obtain ⟨book,h₁,h₂⟩ := hr
  refine ⟨book,fun x y hy => ?_,fun d => h₂ d⟩
  obtain ⟨hp,hu⟩ := legal_cons.mp hy
  have hs : ∃ a b' : Bool, (Cell.pair h).ok x a b' ∧ y c.lo = (a && b') ∧
      y c.hi = (a || b') ∧
      (Cell.pair (S:=S) h).debt a b' = (Cell.pair (S:=S) false).debt (y c.lo) (y c.hi) := by
    refine ⟨orient h (y c.lo) (y c.hi),orient h (y c.hi) (y c.lo),?_⟩
    revert hp
    cases h <;> cases y c.lo <;> cases y c.hi <;>
      simp only [Cell.ok,Cell.debt,orient,sign] <;> decide +kernel
  obtain ⟨a,b',ha,hl,hv,he⟩ := hs
  obtain ⟨z,hz,ea,eb,hw,_⟩ :=
    gate_input (y:=y) (o:=false) hd hl hv
  obtain ⟨h₇,e₇⟩ := hu.change (fun i hi => hw i (ht i hi))
  rw [id_bit] at ea eb
  obtain ⟨u,eu,hc⟩ := h₁ x z (legal_cons.mpr ⟨by rw [ea,eb]; exact ha,h₇⟩)
  refine ⟨u,by rw [snoc_apply,eu,hz],?_⟩
  rw [dues_cons,ea,eb,he,e₇] at hc
  rw [snoc_cost,eu,dues_cons]
  have := (ib_range (z c.lo != z c.hi)).1
  grind

end Coordinated
