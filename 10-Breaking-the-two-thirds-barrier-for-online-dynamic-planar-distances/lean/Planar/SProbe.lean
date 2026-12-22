module
public import Planar.SPostList

@[expose] public section

namespace Planar.SCPU
open Cell QCircuit QCircuit.Layout QPiece RTrace

namespace Pane
variable (b : Pane) (x y v : b.p.V)
noncomputable def meet : b.p.V := (b.model.E.meeting b.model.G b.model.c x y v).choose
theorem meeting : Meeting b.cost x y v (b.meet x y v) :=
  (b.model.E.meeting b.model.G b.model.c x y v).choose_spec
theorem meet_eq (u) (h : Meeting b.cost x y v u) : b.meet x y v = u :=
  RTrace.equal b.model (b.meeting ..) h
end Pane

namespace Deck
variable (d : Deck) (X : List d.V) (a b v y : d.V)
noncomputable def joint :=
  Choice.winner (Common d.b.cost a b v) (fun x => d.b.cost x v) v (d.exposed X)

theorem first (m : d.C.visible (d.want X) v) :
    First d.b.cost (d.C.visible (d.want X)) a b v (d.joint X a b v) := by
  obtain ⟨p,s,_,u⟩ := Choice.wins (Common d.b.cost a b v) (fun x => d.b.cost x v) v
    (by simp [Common,Via,show d.b.cost v v = 0 from d.b.model.E.zero _]) (d.exposed X)
  refine ⟨?_,p,fun x h t => u x ((d.covers X x).mpr h) t⟩
  rcases s with h|h
  · rw [joint,h];exact m
  · exact (d.covers X _).mp h

def incoming (s : d.Post) := s.1 ∈ d.visitors X y ∧ d.markOf s ≠ y ∧
    d.b.cost a y = d.b.cost a (d.markOf s) + d.price s.1 (d.markOf s) y

def arm (e : d.C.Arc (d.want X)) :=
  Arm d.C (d.want X) d.b.cost (d.table (d.want X)) a y e

noncomputable def post (e : d.C.Arc (d.want X)) : d.Post := ⟨e.i,e.x⟩

theorem witness {e : d.C.Arc (d.want X)} (h : d.arm X a y e) :
    d.post X e ∈ d.posts X ∧ d.incoming X a y (d.post X e) := by
  refine ⟨(d.member X _).mpr e.a,(d.visits X _ _).mpr ⟨e.y,h.tip,e.b⟩,h.strict,?_⟩
  have q : d.link e.i e.y = y := h.tip
  exact h.tight.trans (congrArg (d.b.cost a (d.markOf (d.post X e))+·)
    ((d.local_price e.i e.x e.y).symm.trans (congrArg (d.price e.i (d.link e.i e.x)) q)))

theorem findable (m : d.C.visible (d.want X) a) (n : d.C.visible (d.want X) y) (l : a ≠ y) :
    ∃ s ∈ d.posts X, d.incoming X a y s := by
  obtain ⟨e,h⟩ := has_arm (d.C.encoded d.b.c _ d.fee d.b.w) d.bd m n l
  exact ⟨_,d.witness X a y h⟩

theorem restore (s : d.Post) (m : s ∈ d.posts X) (t : d.incoming X a y s) :
    ∃ e, d.arm X a y e ∧ d.post X e = s := by
  obtain ⟨z,h,u⟩ := (d.visits X _ _).mp t.1
  refine ⟨⟨s.1,s.2,z,(d.member X s).mp m,u⟩,⟨h,t.2.1,?_⟩,rfl⟩
  exact t.2.2.trans (congrArg (d.b.cost a (d.markOf s)+·)
    ((congrArg (d.price s.1 (d.markOf s)) h.symm).trans (d.local_price ..)))

theorem done {y} (p : First d.b.cost (d.C.visible (d.want X)) a b v y) (q : y = a ∨ y = b) :
    d.b.meet a b v = y :=
  p.endpoint d.b.model (d.b.meeting a b v) q

theorem apart {y} (p : First d.b.cost (d.C.visible (d.want X)) a b v y)
    (e r : d.C.Arc (d.want X)) (u : d.arm X a y e) (w : d.arm X b y r) (k : e.i ≠ r.i) :
    d.b.meet a b v = y :=
  across (d.C.encoded d.b.c _ d.fee d.b.w) d.bd p (d.b.meeting ..) u w k

theorem descend {y} (p : First d.b.cost (d.C.visible (d.want X)) a b v y)
    (e r : d.C.Arc (d.want X)) (u : d.arm X a y e) (w : d.arm X b y r) (k : e.i = r.i) :
    d.link e.i ((d.child e.i).meet e.x (k.symm ▸ r.x) e.y) = d.b.meet a b v :=
  together (d.C.encoded d.b.c _ d.fee d.b.w) d.bd p (d.b.meeting ..) u w k
    ((d.child e.i).meeting ..)

end Deck
end Planar.SCPU
