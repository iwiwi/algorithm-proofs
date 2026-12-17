module

public import Sorting.Use

@[expose] public section

/-!
# A complete comparison strategy for either shift
-/

namespace Sorting.Stock
noncomputable section
open Finset Jitter

variable {I Ω Q : Type} [Fintype I] [DecidableEq I] {c : Spec} {τ : I → Tag}
  {y : I → Span} {F : Ω → Q → Bool} {P : Ω → Prop} {X : I → Ω → ℝ}
  {a dir : Bool} {u : Finset Key} {l : Finset ℕ}

theorem Engine.move (h : Engine c τ y F P X)
    (hl : l ⊆ Lines.usable c.H) (hm : c.H ≤ 100*l.card)
    (hv : ∀ i ∈ l, loaded c τ (.pivot i))
    (hu : c.h.Active u)
    (hw : ∀ k ∈ u, loaded c τ (before a dir k) ∧ ¬loaded c τ (after a dir k)) :
    Progress c τ y F P X := by
  obtain ⟨p,v,t,ht,hd,hb⟩ := h.choose_bundles hu (fun _ hk => (hw _ hk).1)
  obtain ⟨j,hj,hslot⟩ := Lines.slots h.rules.scales hd c.h.bp (h.rules.star dir).bound
    (hl.trans (Lines.usable_sub _)) hm
  obtain ⟨i,hi⟩ := (hv j hj).nonempty h.rules
  have hy : i ∈ bin τ (.pivot j) := hi
  have hp : j ∈ Lines.usable c.H ∧ (y i).lo = 0 ∧ Lines.Pivot c.H j c.g (y i).hi :=
    h.state.in_bin hy
  have he : (y i).len = (y i).hi := by rw [Span.len,hp.2.1,sub_zero]
  obtain ⟨z,hz,hz'⟩ := hslot (y i).len (by rw [he];exact hp.2.2)
  obtain ⟨r,hr⟩ := h.rules.rd
  have hx (ω) (hω : P ω) : 0 ≤ X i ω ∧ X i ω ≤ (y i).len := by
    rw [he]
    exact ⟨hp.2.1 ▸ (h.here ω hω i).1,(h.here ω hω i).2⟩
  apply (slot_search hr h.rules.scales.pos c.h.bp (y i).pos hz hz'
    (h.oracle.cut i) hx).bind
  intro s d
  by_cases hc : Coarse c.h.R c.g c.h.b (y i).len t (fun k => (c.h.R:ℝ)*p k) s d
  · rcases hc.cost with hs|⟨hs,k,hk,hn⟩
    · exact Game.done _ fun ω hω => h.use_short hi hω.1 hω.2.1 hc hs
    · obtain ⟨h₁,h₂⟩ := h.ready hu (ht hk) (hb k hk) hc hn
      obtain ⟨b,hk'⟩ := h.rules.kd
      let A := fun ω => P ω ∧ s.Has (X i ω) ∧
        Coarse c.h.R c.g c.h.b (y i).len t (fun k => (c.h.R:ℝ)*p k) s d
      have ha : Oracle F A X := h.oracle.restrict fun _ hω => hω.1
      apply (star ha ((hb _ hk).separate hi)
        (fun ω hω => ⟨hω.2.1,fun j _ => h.here ω hω.1 j⟩) (h.rules.star dir) hk'
        (hb _ hk).size h₁ hc (h.state.unit i) rfl hs h₂).ret
          (fun o _ => patch (insert i (v k)) (glue i o) y)
      intro ω hω o n ho
      exact h.use_long hu (Layout.in_batch (ht hk)) (fun _ hk => (hw _ hk).2)
        (hb _ hk) hi hω.1 ho
  · exact Game.done y fun _ hω => (hc hω.2.2).elim

end
end Sorting.Stock
