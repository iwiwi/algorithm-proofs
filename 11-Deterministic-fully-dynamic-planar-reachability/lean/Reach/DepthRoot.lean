module
public import Reach.FiniteDrawing

@[expose] public section

/-! Roots select components without assuming connectedness. The component graph consists of its distinct-endpoint adjacencies. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

def Root (A : State) (r : Nat) := has A r ∧ par A r = r
def plain (E : Wave.Arcs) (u v : Nat) := Wave.arc E u v ∧ u ≠ v
def localG (A : State) (E : Wave.Arcs) (r : Nat) := onSet (plain E) (anc A r)
def forestG (A : State) (u v : Nat) := child A u v ∨ child A v u
def wood (A : State) (r : Nat) := onSet (forestG A) (anc A r)

theorem forest_both (A : State) : both (forestG A) := fun {_ _} p => p.symm
theorem local_clean (A : State) (E : Wave.Arcs) (r : Nat) : clean (localG A E r) :=
  fun _ h => h.2.2.2 rfl

namespace View
variable (g : View A E)
include g

theorem root_at {x : Nat} (h : has A x) : ∃ r, Root A r ∧ anc A r x := by
  by_cases p : par A x=x
  · exact ⟨x,⟨h,p⟩,g.refl h⟩
  obtain ⟨u,k,q⟩ := g.up h p
  obtain ⟨r,t,l⟩ := root_at u
  exact ⟨r,t,g.trans l (g.turn q u (Nat.le_of_lt k))⟩
termination_by pre A x

theorem above_root (t : Root A r) (k : anc A x r) : x=r := by
  by_cases n : x=r
  · exact n
  have m := (g.climb k n).2
  exact False.elim (m.2.2 t.2)

theorem unique_root (t : Root A r) (h : Root A s) (k : anc A r x) (l : anc A s x) :
    r=s := (g.chained k l).elim (g.above_root h) (fun q => (g.above_root t q).symm)

theorem lower_root (t : Root A r) (k : anc A r x) (h : anc A y x) : anc A r y := by
  rcases g.chained k h with v|v
  · exact v
  rw [g.above_root t v]; exact g.refl t.1

theorem closed (t : Root A r) (k : anc A r x) (h : Wave.arc E x y) : anc A r y := by
  rcases Nat.le_total (pre A x) (pre A y) with m|m
  · exact g.trans k (g.turn h k.last m)
  exact g.lower_root t k (g.turn (g.symm h) (g.source (g.symm h)) m)

theorem symmetric : both (plain E) := fun {_ _} e => ⟨g.symm e.1,Ne.symm e.2⟩

theorem wood_sub (h : wood A r x y) : localG A E r x y := by
  refine ⟨h.1,h.2.1,?_⟩
  rcases h.2.2 with p|p
  · exact ⟨(g.parent_edge p).2.2,p.2.2⟩
  exact ⟨g.symm (g.parent_edge p).2.2,Ne.symm p.2.2⟩

theorem wood_route (k : anc A r x) : Path (wood A r) r x := by
  have p := g.descend k
  have l := k.first
  clear k
  induction p with
  | nil => exact .nil
  | step p e ih =>
    have h := (g.parent_edge e).1
    have m := g.nested p l
    exact ih.step ⟨m,g.trans m h,.inl e⟩

theorem wood_link (h : anc A r x) (k : anc A r y) : Path (wood A r) x y :=
  (((forest_both A).on _).rev (g.wood_route h)).trans (g.wood_route k)

theorem joined (r : Nat) : linked (localG A E r) := by
  rintro x y ⟨_,p,_⟩ ⟨_,q,_⟩
  exact (g.wood_link p q).expand (fun _ _ h => .edge (g.wood_sub h))

end View

end Reach.DF
