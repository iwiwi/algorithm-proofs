module
public import Planar.SFixMeet

@[expose] public section

namespace Planar.SCPU
open Cell QCircuit QCircuit.Layout QPiece RTrace
theorem Pane.elect (b : Pane) (a x v : b.p.V) (L : List b.p.V) (u : ∀ y, y ∈ L) :
    Choice.winner (Common b.cost a x v) (fun y => b.cost y v) v L = b.meet a x v := by
  let q := Choice.winner (Common b.cost a x v) (fun y => b.cost y v) v L
  obtain ⟨h,_,_,k⟩ := Choice.wins (Common b.cost a x v) (fun y => b.cost y v) v
    (by simp [Common,Via,show b.cost v v = 0 from b.model.E.zero _]) L
  have p : First b.cost (fun _ => True) a x v q := ⟨trivial,h,fun z _ m => k z (u z) m⟩
  exact (p.taken b.model (b.meeting a x v) trivial).symm

namespace Ctx
variable {I : Type} {G : Ctx I} {b : I → Pane} {t : I → Nat} {W : Nat}
    {tag : ∀ i, (b i).p.D → Nat} {D : ∀ i, List (b i).p.D}
    {fee : I → Nat} {a x v y : ∀ i, (b i).p.V}

theorem Leaf.common (w : G.Leaf b tag D fee) (h : G.Small (fun i => (b i).p.h))
    (na : G.Idx (fun i => (b i).a.v (a i))) (nx : G.Idx (fun i => (b i).a.v (x i)))
    (nv : G.Idx (fun i => (b i).a.v (v i))) (ny : G.Idx (fun i => (b i).a.v (y i))) :
    G.Check (fun i => Common (b i).cost (a i) (x i) (v i) (y i)) := by
  have r := w.distance h ny nv
  exact (Check.eq (w.distance h na nv) ((w.distance h na ny).add r)).and
    (Check.eq (w.distance h nx nv) ((w.distance h nx ny).add r))

theorem Leaf.points (w : G.Leaf b tag D fee) (h : G.Small (fun i => (b i).p.h)) :
    G.Roster (A:=fun i => (b i).p.V) (fun i => (b i).a.v) (fun i => (D i).map (b i).p.A.vertex) :=
  ⟨w.v,(w.darts.map (B:=fun i => (b i).p.V) (fun i => (b i).a.v) (fun i => (b i).p.A.vertex)
    (w.edges (e:=fun i : Item D => i.x) w.darts.access w.darts.code).1).quick
      (h.le (fun i => Nat.le_of_eq (w.size i)))⟩

theorem Leaf.meet (w : G.Leaf b tag D fee) (h : G.Small (fun i => (b i).p.h))
    (na : G.Idx (fun i => (b i).a.v (a i))) (nx : G.Idx (fun i => (b i).a.v (x i)))
    (nv : G.Idx (fun i => (b i).a.v (v i))) :
    G.Idx (fun i => (b i).a.v ((b i).meet (a i) (x i) (v i))) := by
  let L i := (D i).map (b i).p.A.vertex
  have u (i) (y) : y ∈ L i := by
    obtain ⟨e,rfl⟩ := (b i).p.G.stars.full y
    exact List.mem_map.mpr ⟨e,(w.list i).mem_iff.mpr ((b i).p.G.darts.all _),rfl⟩
  have r := w.points h
  have s := w.pull r.access
  have g := h.pull r.access
  have m := s.common g (na.pull r.access) (nx.pull r.access) (nv.pull r.access) r.code
  have p : G.Codes (A:=fun i => (b i).p.V) (fun i y => (b i).cost y (v i)) :=
    ⟨_,w.price.capCost,fun i _ => (b i).maxPrice _ (w.limit i) _ _⟩
  have c := r.winner (fun i => Common (b i).cost (a i) (x i) (v i))
    (fun i y => (b i).cost y (v i)) v nv (w.distance h nv nv) m
    (s.distance g r.code (nv.pull r.access)) p
  exact ⟨(c.quick (h.le (by simp [w.size]))).same (fun i =>
    congrArg (fun y => nat ((b i).a.v y)) ((b i).elect _ _ _ _ (u i))),w.v.count _⟩

theorem Leaf.meets (w : G.Leaf b tag D fee) (h : G.Small (fun i => (b i).p.h)) : G.Meets b t :=
  fun ⦃_ _ _ _ _ _⦄ l m n p => ((w.pull l).meet (h.pull l) m n p).1.paid _

theorem Meets.base (u : G.Meets (fun i => (b i).packed W) t) : G.Meets b t := by
  intro J H f a x v h k l m
  exact (u (a:=a) (b:=x) (v:=v) h k l m).same (fun j =>
    congrArg (fun y => nat ((b (f j)).a.v y)) ((b (f j)).packedMeet _ _ _ W))

theorem Meets.weaken {y} (u : G.Meets b t) (h : G.Bound t y) : G.Meets b y :=
  fun ⦃_ _ _ _ _ _⦄ l m n p => (u l m n p).weaken (h.pull l)

end Ctx
end Planar.SCPU
