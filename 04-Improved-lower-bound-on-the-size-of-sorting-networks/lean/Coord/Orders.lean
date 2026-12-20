module

public import Coord.Routes

/-! # List demands and simultaneous witnesses -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

open Supply

variable {n R : Nat}

/-- The requests passed back from a continuation have one entry per block. -/
inductive Orders (f : Paint R) (c : Scope (10*R)) :
    List (Plan n R) → List (Request (10*R)) → Prop
  | nil : Orders f c [] []
  | cons {w p a q r s} (ha : need c false (color f a) q) (hr : Orders f c r s) :
      Orders f c (⟨w,p,a⟩::r) (q::s)

/-- All of the requests are witnessed on the same probability space. -/
inductive Fills (f : Paint R) (c : Scope (10*R)) :
    List (Plan n R) → List (Request (10*R)) → List (Live n (10*R)) → Prop
  | nil : Fills f c [] [] []
  | cons {w p a A q r s t}
      (ha : gives c false (color f a) q A) (hr : Fills f c r s t) :
      Fills f c (⟨w,p,a⟩::r) (q::s) (⟨w,p,A⟩::t)

variable {f : Paint R} {c : Scope (10*R)}
variable {l l' r : List (Plan n R)} {s : List (Request (10*R))}
variable {t : List (Live n (10*R))} {w p : Fin n} {a : Code R} {q : Request (10*R)}
variable {k : Nat} {net : Net n} {e : Edges R}

theorem Orders.take (h : Orders f c (⟨w,p,a⟩::r) s) :
    ∃ q s', s = q::s' ∧ need c false (color f a) q ∧ Orders f c r s' := by
  cases h with
  | cons ha hr => exact ⟨_,_,rfl,ha,hr⟩

theorem Fills.take (h : Fills f c (⟨w,p,a⟩::r) (q::s) t) :
    ∃ A t', t = ⟨w,p,A⟩::t' ∧ gives c false (color f a) q A ∧ Fills f c r s t' := by
  cases h with
  | cons ha hr => exact ⟨_,_,rfl,ha,hr⟩

theorem Orders.back (h : Orders f c.next l s) (hc : c.complete) :
    Orders f c l s := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (ha.back hc) ih

theorem Fills.next (h : Fills f c l s t) : Fills f c.next l s t := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons ha.next ih

theorem Fills.sites (h : Fills f c l s t) : footprint t = layout l := by
  induction h with
  | nil => rfl
  | cons ha _ ih => rw [footprint_cons,layout_cons,ha.face,color_face,ih]

theorem Fills.safe (h : Fills f c l s t) (hr : Routed net l) :
    ∀ a ∈ t, a.t.Safe c ∧ Routes net a.w a.p a.t.face := by
  induction h with
  | nil => simp
  | cons ha _ ih =>
    obtain ⟨h₁,h₂⟩ := routed_cons.mp hr
    rw [List.forall_mem_cons]
    exact ⟨⟨ha.safe,by rw [ha.face,color_face]; exact h₁⟩,ih h₂⟩

theorem Orders.any (f : Paint R) (v : Fin R) (l : List (Plan n R)) :
    ∃ s, Orders f (scope R v.val) l s := by
  induction l with
  | nil => exact ⟨[],.nil⟩
  | cons a l ih =>
    obtain ⟨w,p,a⟩ := a
    obtain ⟨s,hs⟩ := ih
    cases a with
    | due h j =>
      exact ⟨_,.cons ((Tag.fair f j _).call (stock v) (sign false h)) hs⟩
    | _ => exact ⟨none::s,.cons rfl hs⟩

/-- Reorder demands contravariantly, realizations covariantly. -/
theorem pull (hp : l.Perm l') (h : Orders f c l' s) :
    ∃ s', Orders f c l s' ∧ ∀ t, Fills f c l s' t →
      ∃ t', t.Perm t' ∧ Fills f c l' s t' := by
  induction hp generalizing s with
  | nil =>
    cases h
    exact ⟨[],.nil,fun t ht => ⟨t,.refl _,ht⟩⟩
  | cons a _ ih =>
    obtain ⟨w,p,a⟩ := a
    obtain ⟨q,s',rfl,h₁,h₂⟩ := h.take
    obtain ⟨s,hs,hg⟩ := ih h₂
    refine ⟨_,.cons h₁ hs,?_⟩
    intro t ht
    obtain ⟨A,t,rfl,h₃,h₄⟩ := ht.take
    obtain ⟨t',hp,ht'⟩ := hg t h₄
    exact ⟨_,.cons _ hp,.cons h₃ ht'⟩
  | swap a b l =>
    obtain ⟨w,p,a⟩ := a
    obtain ⟨v,u,b⟩ := b
    obtain ⟨q₁,s₁,rfl,h₁,ht⟩ := h.take
    obtain ⟨q₂,s₂,rfl,h₂,hs⟩ := ht.take
    refine ⟨_,.cons h₂ (.cons h₁ hs),?_⟩
    intro t ht
    obtain ⟨B,t,rfl,h₃,h₄⟩ := ht.take
    obtain ⟨A,t,rfl,h₅,h₆⟩ := h₄.take
    exact ⟨_,.swap _ _ _,.cons h₅ (.cons h₃ h₆)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨s₁,h₁,h₂⟩ := ih₂ h
    obtain ⟨s₂,h₃,h₄⟩ := ih₁ h₁
    refine ⟨s₂,h₃,fun t ht => ?_⟩
    obtain ⟨u,hu,hv⟩ := h₄ t ht
    obtain ⟨v,hw,hx⟩ := h₂ u hv
    exact ⟨v,hu.trans hw,hx⟩

def Handles (net : Net n) (k : Nat) (e : Edges R) (l : List (Plan n R)) :=
  ∀ (f : Paint R) s, Orders f (scope R k) l s →
    ∃ t, Fills f (scope R k) l s t ∧ Reach net t (fun d => spent f d k e)

theorem Handles.perm (h : Handles net k e l) (hp : l.Perm l') : Handles net k e l' := by
  intro f s hs
  obtain ⟨s',ho,hh⟩ := pull hp hs
  obtain ⟨t,ht,hr⟩ := h f s' ho
  obtain ⟨u,hu,hf⟩ := hh _ ht
  exact ⟨u,hf,hr.perm hu⟩

end Coordinated
