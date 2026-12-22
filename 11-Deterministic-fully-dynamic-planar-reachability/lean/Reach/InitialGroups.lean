module
public import Reach.KeyLifts

@[expose] public section

/-! Initial support input is the family of component drawings,
without any supplied deletion law, spanning edges or hierarchy. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports
variable {V E : Type} [DecidableEq V] {p : Ends V E} {U : List V}
  {N : V → Nat} {S : PredV E} {s z z' : Live E} {A B C : V → VertexTree V}
  {next : Live E → Operation E → Live E} {inv : Live E → Prop}
  {step : Live E → (V → VertexTree V) → Operation E → V → VertexTree V}
  {n i j k b : Nat} {D : PredV Nat} {bank old : Cache} {scope : Signal Nat}
  {c : Component n} {ι : c.ports → V} {η : c.f.Edge → E}
variable {g h : Group n V E} {G H : List (Group n V E)}
    {o a u : Cache} {pay time work : Nat}

def identifies (p : Ends V E) (N : V → Nat) (g : Group n V E) :=
  Inject g.port ∧ Inject g.key ∧ (∀ a, p (g.key a) = relabel g.c.support g.port a) ∧
    ∀ v, N (g.port v) = 4*g.c.a v

structure Family (p : Ends V E) (N : V → Nat) (G : List (Group n V E)) : Prop where
  disjoint : clean G
  labels : ∀ g, g ∈ G → identifies p N g

omit [DecidableEq V] in
theorem Family.on_list (l : Family p N G) (m : g ∈ G) (x) :
    g.c.dom (N (g.port x)) = true := by
  rw [(l.labels _ m).2.2.2]
  exact tag_on.mpr ⟨_,rfl,rfl⟩

omit [DecidableEq V] in
theorem Group.touch (d : identifies p N g) {x : V} {j : g.c.f.Edge}
    (t : meets p (g.key j) x) : g.c.dom (N x) = true := by
  have z (y) : g.c.dom (N (g.port y)) = true := by
    rw [d.2.2.2]; exact tag_on.mpr ⟨_,rfl,rfl⟩
  rw [meets,d.2.2.1] at t
  rcases t with rfl|rfl <;> exact z _

omit [DecidableEq V] in
theorem Family.draw (l : Family p N G) (m : s.live = member (labelsOf G))
    (tree : ∀ e, s.tree e → s.live e) : Draw p N s G := by
  have act (e) (t : s.live e) : ∃ g, g ∈ G ∧ ∃ i, g.key i = e := by
    rw [m] at t
    obtain ⟨g,r,q⟩ := List.mem_flatMap.mp t
    obtain ⟨i,_,eq⟩ := List.mem_map.mp q
    exact ⟨_,r,_,eq⟩
  refine ⟨l.disjoint,?_,act⟩
  intro g z
  have d := l.labels g z
  refine ⟨⟨d.1,d.2.1,d.2.2.1,?_,?_⟩,d.2.2.2⟩
  · intro a; rw [m]
    exact List.mem_flatMap.mpr ⟨_,z,List.mem_map.mpr ⟨a,g.c.all _,rfl⟩⟩
  intro e t x b
  obtain ⟨h,y,j,rfl⟩ := act _ (tree _ t)
  by_cases eq : g = h
  · subst h; exact ⟨_,rfl⟩
  exact (separate l.disjoint z y eq _ (l.on_list z x) (Group.touch (l.labels _ y) b)).elim

omit [DecidableEq V] in
theorem Family.initial (l : Family p N G) : ∃ s, Draw p N s G ∧ s.live = member (labelsOf G) := by
  let off : PredV E := fun _ => False
  exact ⟨⟨(off,off),_,off,0⟩,l.draw rfl (fun _ u => u.elim),rfl⟩

omit [DecidableEq V] in
theorem Group.pack (d : identifies p N g) :
    Packing p (6*n) (member (g.c.edges.map g.key)) := by
  obtain ⟨q,h⟩ := set_keys g.c.plane.vertices g.c.support d.2.1
  obtain ⟨r,z⟩ := set_keys g.c.plane.faces g.c.dual d.2.1
  refine .one (h.sphere z d.2.1 g.c.plane) (h.cubic g.c.regular) g.c.order_size ⟨d.1,?_⟩
  intro e m
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  rw [d.2.2.1]; simp [relabel,h a]

omit [DecidableEq V] in
theorem Family.pack (l : Family p N G) : Packing p (6*n) (member (labelsOf G)) := by
  induction G with
  | nil => exact (show member (labelsOf ([] : List (Group n V E))) = (fun _ => False)
            from by funext e; exact propext ⟨fun h => (nomatch h),fun h => h.elim⟩).symm ▸ Packing.nil
  | cons g G ih =>
    have b := l.labels g (.head _)
    have h : Family p N G := ⟨l.disjoint.2,fun _ u => l.labels _ (.tail _ u)⟩
    have eq : member (labelsOf (g::G)) =
        Free.unite (member (g.c.edges.map g.key)) (member (labelsOf G)) :=
      funext (fun _ => propext List.mem_append)
    rw [eq]
    refine .union (Group.pack b) (ih h) ?_
    rintro x ⟨e,m,t⟩ ⟨f,q,w⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,y,r⟩ := List.mem_flatMap.mp q
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp r
    exact l.disjoint.1 _ (Group.touch b t) (all_ports y _ (Group.touch (h.labels _ y) w))

end Reach.Pairs
