module
public import Reach.Layer

@[expose] public section

/-! Changing the vertex type of a component inside the global pool.
Only endpoints of that component have to match. -/
namespace Reach.Patch
open Flux
variable {V E Y : Type} {p : Ends V E} {q : Ends Y E}
    {S A T : PredV E} {w : Nat} {i : Y → V}

structure Include (q : Ends Y E) (p : Ends V E) (S : PredV E) (i : Y → V) : Prop where
  vertices : Inject i
  ends : ∀ e, S e → p e = relabel q i e

namespace Include
variable (h : Include q p S i)
include h

theorem push (ok : sub T S) {x y : Y} (r : Path (links q T) x y) :
    Path (links p T) (i x) (i y) := by
  apply r.map i
  rintro _ _ ⟨e,m,j⟩
  have b := joins_map j i
  rw [joins,← h.ends _ (ok e m)] at b
  exact .edge ⟨_,m,b⟩

theorem lift (ok : sub T S) {x y : Y} (r : Path (links p T) (i x) (i y)) :
    Path (links q T) x y := by
  have aux {v : V} (t : Path (links p T) (i x) v) :
      ∃ z, i z = v ∧ Path (links q T) x z := by
    induction t with
    | nil => exact ⟨_,rfl,.nil⟩
    | step _ arc ih =>
      obtain ⟨z,rfl,path⟩ := ih
      obtain ⟨e,m,j⟩ := arc
      rcases j with b|b <;> rw [h.ends _ (ok e m),relabel,Prod.mk.injEq] at b
      · exact ⟨_,b.2,path.step ⟨e,m,.inl (by rw [← h.vertices b.1])⟩⟩
      · exact ⟨_,b.1,path.step ⟨e,m,.inr (by rw [← h.vertices b.2])⟩⟩
  obtain ⟨z,eq,t⟩ := aux r
  exact h.vertices eq ▸ t

theorem lift_layer (l : Layer q w A T) (valid : sub A S) : Layer p w A T := by
  have inc := l.selected.trans valid
  refine ⟨l.selected,?_,?_,?_⟩
  · intro e m t
    rw [h.ends _ (inc e m)] at t
    exact l.acyclic e m (h.lift ((drop_sub _ _).trans inc) t)
  · intro e m
    rw [linked,h.ends _ (valid e m)]
    exact h.push inc (l.full _ m)
  · intro a k few
    have correspond (e) (m : S e) : Boundary.cut p a e ↔ Boundary.cut q (a ∘ i) e := by
      rw [Boundary.cut,h.ends _ m]; rfl
    have local' := few.sub (Q := fun e => T e ∧ Boundary.cut q (a ∘ i) e)
      (Nat.le_refl _) (fun e f => ⟨f.1,(correspond _ (inc _ f.1)).mpr f.2⟩)
    exact (l.width _ _ local').sub (Nat.le_refl _) (fun e f =>
      ⟨f.1,(correspond _ (valid _ f.1)).mp f.2⟩)

theorem lift_law (z : Law q w S) : Law p w S := by
  obtain ⟨r,t,l,d⟩ := z
  exact ⟨r,t,fun a b u => ⟨(l _ _ u).1,h.lift_layer (l _ _ u).2 (l _ _ u).1⟩,d⟩

end Include
end Reach.Patch
