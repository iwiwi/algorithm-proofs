module

public import Coord.Orders

/-! # Universal continuation at the next boundary -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

open Supply

variable {n R : Nat} {net : Net n} {k : Nat} {c : CE n} {e : Edges R}
variable {p q : Fin n} {o : Bool} {v : Fin R}
variable {a b l u d g : Code R} {z : Link R}
variable {r : List (Plan n R)}

def newPlan (c : CE n) (o : Bool) (p q : Fin n) (l u d g : Code R) (r : List (Plan n R)) :=
  (⟨left c o,right c o,l.flip o⟩ :: ⟨right c o,left c o,u.flip o⟩ ::
   ⟨p,p,d.flip o⟩ :: ⟨q,q,g.flip o⟩ :: r : List (Plan n R))

section
variable {f : Paint R} {h : Scope (10*R)} {Q : Request (10*R)} {A : Cell (10*R)}

theorem map_in (hn : need h false (color f (a.flip o)) Q) : need h o (color f a) Q := by
  rw [color_flip] at hn
  exact hn.unreflect

theorem map_out (hn : need h o (color f (a.flip o)) Q) : need h false (color f a) Q := by
  have := hn.reflect
  rwa [← color_flip,Port.flip_twice] at this

theorem to_input (hg : gives h false (color f a) Q A) :
    gives h o (color f (a.flip o)) Q (A.reflect o) := by
  apply gives.unreflect
  rwa [← color_flip,Port.flip_twice]

theorem to_output (hg : gives h o (color f a) Q A) :
    gives h false (color f (a.flip o)) Q (A.reflect o) := by
  rw [color_flip]; exact hg.reflect

end

/-- Outputs make their requests first. Only after the old witnesses are
fixed does the proof choose the new witnesses and extend the whole run. -/
theorem Handles.step (hr : Handles net v.val e (⟨c.lo,p,a⟩::⟨c.hi,q,b⟩::r))
    (hc : Clear c p q a.face b.face (layout r))
    (hs : Schema v (a.flip o) (b.flip o) l u d g z) :
    Handles (net++[c]) (v.val+1) (add e z) (newPlan c o p q l u d g r) := by
  intro f s h
  rw [Supply.succ] at h ⊢
  have ho := h.back (closed R v.val)
  obtain ⟨ql,s₁,rfl,hl,h₁⟩ := ho.take
  obtain ⟨qu,s₂,rfl,hu,h₂⟩ := h₁.take
  obtain ⟨qd,s₃,rfl,hd,h₃⟩ := h₂.take
  obtain ⟨qg,s₄,rfl,hg,h₄⟩ := h₃.take
  obtain ⟨qa,qb,ha,hb,hm⟩ := hs.move f o (map_in hl) (map_in hu) (map_in hd) (map_in hg)
  obtain ⟨t,ht,hh⟩ := hr f (qa::qb::s₄) (.cons (map_out ha) (.cons (map_out hb) h₄))
  obtain ⟨A,t₁,rfl,hA,ht₁⟩ := ht.take
  obtain ⟨B,t₂,rfl,hB,ht₂⟩ := ht₁.take
  obtain ⟨L,U,D,F,hL,hU,hD,hF,hj⟩ := hm (to_input hA) (to_input hB)
  refine ⟨newLive c o p q L U D F t₂,
    .cons (to_output hL) (.cons (to_output hU) (.cons (to_output hD)
      (.cons (to_output hF) ht₂.next))),hh.advance ?_ hj (fun δ => spent_step f δ v e z)⟩
  rw [hA.face,hB.face,color_face,color_face,ht₂.sites]
  exact hc

theorem Handles.settled (hr : Handles net k e (⟨c.lo,p,.done⟩::⟨c.hi,q,.done⟩::r))
    (hc : Clear c p q .done .done (layout r)) :
    Handles (net++[c]) k e (newPlan c false p q .done .done .null .null r) := by
  intro f s h
  obtain ⟨ql,s₁,rfl,hl,h₁⟩ := h.take
  obtain ⟨qu,s₂,rfl,hu,h₂⟩ := h₁.take
  obtain ⟨qd,s₃,rfl,hd,h₃⟩ := h₂.take
  obtain ⟨qg,s₄,rfl,hg,h₄⟩ := h₃.take
  simp only [Port.flip_false,color,need] at hl hu hd hg
  subst ql qu qd qg
  obtain ⟨t,ht,hh⟩ := hr f (none::none::s₄) (.cons rfl (.cons rfl h₄))
  obtain ⟨A,t₁,rfl,hA,ht₁⟩ := ht.take
  obtain ⟨B,t₂,rfl,hB,ht₂⟩ := ht₁.take
  simp only [color] at hA hB
  cases hA with
  | @done Y hY =>
    cases hB with
    | @done Z hZ =>
      have hj := (Plays.settled hY hZ).jump (mint:=fun _ => 0)
        (by intro τ ht; simp only [sumListRat,Cell.reserve]; decide +kernel)
      refine ⟨_,.cons (.done (hY.and hZ)) (.cons (.done (hY.or hZ))
        (.cons .null (.cons .null ht₂))),?_⟩
      exact hh.advance (o:=false) (by rw [ht₂.sites]; exact hc) hj (fun _ => (Rat.add_zero _).symm)

theorem Handles.turn {w : Fin n} {j : Bool} (hr : Handles net k e (⟨w,p,.pair j⟩::r)) :
    Handles net k e (⟨p,w,.pair (!j)⟩::r) := by
  intro f s h
  obtain ⟨qa,s₁,rfl,ha,h₁⟩ := h.take
  change qa = none at ha; subst qa
  obtain ⟨t,ht,hh⟩ := hr f (none::s₁) (.cons rfl h₁)
  obtain ⟨A,t₁,rfl,hA,ht₁⟩ := ht.take
  simp only [color] at hA; cases hA
  exact ⟨_,.cons (.pair _) ht₁,hh.turn j⟩

theorem Handles.siblings {j : Bool} (hr : Handles net k e (⟨c.lo,c.hi,.pair j⟩::r))
    (hd : c.lo ≠ c.hi) (h₀ : ∀ i ∈ layout r, Away c i) :
    Handles (net++[c]) k e (⟨c.lo,c.hi,.pair false⟩::r) := by
  intro f s h
  obtain ⟨qa,s₁,rfl,ha,h₁⟩ := h.take
  change qa = none at ha; subst qa
  obtain ⟨t,ht,hh⟩ := hr f (none::s₁) (.cons rfl h₁)
  obtain ⟨A,t₁,rfl,hA,ht₁⟩ := ht.take
  simp only [color] at hA; cases hA
  exact ⟨_,.cons (.pair _) ht₁,hh.siblings j hd (by rw [ht₁.sites]; exact h₀)⟩

end Coordinated
