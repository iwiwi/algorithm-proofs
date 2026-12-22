module
public import Planar.SDispatch

@[expose] public section

namespace Planar.SCPU
open Cell QPiece QFast QSettle

namespace Pane
variable (b : Pane)

def atomRect (e : b.p.D) : Rect b.p.D b.p.V :=
  ⟨e,[b.p.A.vertex e],[b.p.A.End e]⟩

def primitive (s : b.p.V) : Problem b.p.V b.p.D :=
  ⟨b.p.graph,b.c.weight b.w,fun _ => True,fun v a => v=s ∧ a=0⟩

theorem atom_cover (s : b.p.V) (l : List b.p.D) (h : ∀ e, e ∈ l) :
    Rect.Cover (fun e _ _ => b.c.weight b.w e) (l.map b.atomRect) (Arc (b.primitive s)) := by
  constructor
  · intro r m
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
    refine ⟨?_,by simp [atomRect,Rect.full]⟩
    intro i j k l p q; change j < 1 at q;omega
  intro x y a
  constructor
  · rintro ⟨r,m,u,v,t⟩
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
    exact ⟨trivial,trivial,e,(List.mem_singleton.mp u).symm,(List.mem_singleton.mp v).symm,t⟩
  · rintro ⟨_,_,e,rfl,rfl,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨e,h _,rfl⟩,List.mem_cons_self,List.mem_cons_self,rfl⟩

theorem atom_size (l : List b.p.D) : Rect.volume (l.map b.atomRect) = 2*l.length := by
  rw [Rect.volume,QCircuit.total_map]
  exact Credit.total_const l 2

theorem atom_seeds (s : b.p.V) : Seeds (b.primitive s) [s] (fun _ => some 0) := by
  intro v a; simp [primitive,eq_comm]

theorem atom_start (s : b.p.V) : Starts (b.primitive s) s (b.cost s) := by
  refine ⟨fun x _ => (b.p.correct _ s x).1,fun _ => ⟨rfl,rfl⟩,?_,
    b.model.E.zero _,?_,?_⟩
  · rintro _ _ _ ⟨rfl,rfl⟩;exact Nat.le_of_eq (b.model.E.zero _)
  · intro e
    exact (b.p.correct (b.c.weight b.w) s (b.p.A.End e)).2 _
      ((b.p.correct _ s (b.p.A.vertex e)).1.append (.cons e (.nil _)))
  · intro _ no;exact False.elim (no trivial)

noncomputable def allFrom (s : b.p.V) :=
  sparse b.a.v (fun x => nat (b.cost s x)) b.p.G.vertices.list

end Pane

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {r : J → I} {b : I → Pane}
    {tag : ∀ i, (b i).p.D → Nat} {D : ∀ i, List (b i).p.D}
    {fee : I → Nat} {s x : ∀ i, (b i).p.V}

structure Leaf (G : Ctx I) (b : I → Pane) (tag : ∀ i, (b i).p.D → Nat)
    (D : ∀ i, List (b i).p.D) (fee : I → Nat) : Prop where
  v : G.Codes (A:=fun i => (b i).p.V) (fun i => (b i).a.v)
  darts : G.Roster (A:=fun i => (b i).p.D) tag D
  list : ∀ i, (D i).Perm (b i).p.G.darts.list
  price : G.PriceSize b fee
  limit : ∀ i, Bounded (b i).p (fee i) (b i).w
  edges : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃r : J → I⦄ ⦃e : ∀ j, (b (r j)).p.D⦄,
    Access G H r → H.Idx (fun j => tag (r j) (e j)) →
      H.Idx (fun j => (b (r j)).a.v ((b (r j)).p.A.vertex (e j))) ∧
      H.Idx (fun j => (b (r j)).a.v ((b (r j)).p.A.End (e j))) ∧
      H.Idx (fun j => (b (r j)).c.weight (b (r j)).w (e j))

theorem Leaf.pull (u : G.Leaf b tag D fee) (a : Access G H r) :
    H.Leaf (fun j => b (r j)) (fun j => tag (r j)) (fun j => D (r j)) (fun j => fee (r j)) :=
  ⟨u.v.pull a,u.darts.pull a,fun _ => u.list _,u.price.pull a,fun _ => u.limit _,
    fun ⦃_ _ _ _⦄ h => u.edges (a.comp h)⟩

theorem Leaf.size (u : G.Leaf b tag D fee) (i : I) : (D i).length = (b i).p.h :=
  (u.list i).length_eq.trans (b i).p.G.darts.length

theorem Leaf.job (u : G.Leaf b tag D fee) (s : ∀ i, (b i).p.V) :
    G.Job (T:=fun i => (b i).p.D) (V:=fun i => (b i).p.V) (E:=fun i => (b i).p.D)
      tag (fun i => (b i).a.v) (fun i => (D i).map (b i).atomRect)
      (fun i e _ _ => (b i).c.weight (b i).w e) (fun i => (b i).primitive (s i))
      (fun i => (b i).p.h) := by
  refine ⟨u.darts.name,u.v,fun i => (b i).a.inj,⟨?_,?_,?_⟩,?_,?_⟩
  · let U := Item (A:=fun i => (b i).p.D) D
    let C := fun i => Rect.raw (tag i) (b i).a.v
    have z := u.edges (e:=fun i : U => i.x) u.darts.access u.darts.code
    apply Paid.same ((u.darts.items (fun i e => C i ((b i).atomRect e))
      (u.darts.code.1.pair ((z.1.1.pair (null _)).pair (z.2.1.1.pair (null _))))).le
        (fun i => Nat.le_of_eq (u.size i)))
    intro i;rw [seq_map]
  · exact Bound.le _ (by simp [u.size])
  · exact Bound.double _ (by intro i;rw [Pane.atom_size,u.size];omega)
  · intro J H f z x y a _ _ _ k _ _
    exact (u.edges (e:=fun i => (z i).id) a k).2.2
  · intro i;exact (b i).atom_cover _ _ (fun e => (u.list i).mem_iff.mpr ((b i).p.G.darts.all e))

theorem Leaf.forward (u : G.Leaf b tag D fee) (a : G.Idx (fun i => (b i).a.v (s i))) :
    G.Paid (fun i => (b i).allFrom (s i)) (fun i => (b i).p.h) := by
  apply (u.darts.size (u.price.darts.mono (fun i => Nat.le_of_eq (u.size i))) |>.le
    (t:=fun i => (b i).p.h) (fun i => Nat.le_of_eq (u.size i))).bind
  let K := G.extend (fun i => nat (D i).length)
  have y : Access G K id := (Access.refl G).ext
  have k : K.Idx (fun i => (b i).p.h) :=
    ⟨K.here.right.same (fun i => congrArg nat (u.size i)),u.price.darts⟩
  exact ((u.pull y).job s).single (s:=s) (δ:=fun i => (b i).cost (s i))
    (X:=fun i => (b i).p.G.vertices.list)
    u.price.darts (a.pull y) (fun i => (b i).atom_start _) (fun i => (b i).p.G.vertices)
    (fun i => (b i).atom_seeds _) (fun i _ _ => (b i).maxPrice _ (u.limit i) _ _)
    u.price.capCost (fun i => (b i).p.G.vertices.unique)
    (fun i x => ⟨fun _ => trivial,fun _ => (b i).p.G.vertices.all _⟩)
    (fun i => by rw [(b i).p.G.vertices.length];exact (b i).p.vertices)
    k (Bound.self _ _)

theorem Leaf.distance (u : G.Leaf b tag D fee) (h : G.Small (fun i => (b i).p.h))
    (a : G.Idx (fun i => (b i).a.v (s i))) (v : G.Idx (fun i => (b i).a.v (x i))) :
    G.Idx (fun i => (b i).cost (s i) (x i)) :=
  ⟨(((u.forward (s:=s) a).quick h).get v).same (fun i =>
    sparse.entry (b i).a.inj ((b i).p.G.vertices.all _) _),u.price.point u.limit s x⟩

end Ctx
end Planar.SCPU
