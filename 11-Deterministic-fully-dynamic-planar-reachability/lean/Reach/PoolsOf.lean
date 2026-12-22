module
public import Reach.Groups

@[expose] public section

/-! Subcubic degree is inherited globally. In particular, a drawn
endpoint state itself supplies the finite list required by the
dynamic matching controller. -/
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

omit [DecidableEq V] in
theorem map_once {f : V → E} (h : Inject f) (d : U.Nodup) : (U.map f).Nodup := by
  induction U with
  | nil => exact .nil
  | cons x u ih =>
    obtain ⟨l,k⟩ := List.nodup_cons.mp d
    rw [List.map_cons]
    apply List.nodup_cons.mpr
    refine ⟨?_,ih k⟩
    intro a
    obtain ⟨y,t,r⟩ := List.mem_map.mp a
    exact l (h r ▸ t)

def namesOf (G : List (Group n V E)) := G.flatMap fun g => (allDarts g.c.L).map g.port
noncomputable def labelsOf (G : List (Group n V E)) := G.flatMap fun g => g.c.edges.map g.key

omit [DecidableEq V] in
theorem ports_once (d : clean G) (x : ∀ g, g ∈ G → Fits p N s g) : (namesOf G).Nodup := by
  induction G with
  | nil => exact .nil
  | cons g G ih =>
    have a := x g (.head _)
    apply List.nodup_append.mpr
    refine ⟨map_once a.image.vertices g.c.plane.vertices.unique,ih d.2 (fun h m => x h (.tail _ m)),?_⟩
    rintro v l _ r rfl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp l
    obtain ⟨h,m,w⟩ := List.mem_flatMap.mp r
    obtain ⟨j,_,eq⟩ := List.mem_map.mp w
    have t := named_port (x h (.tail _ m)) j
    rw [eq] at t
    exact d.1 _ (named_port a i) (all_ports m _ t)

omit [DecidableEq V] in
theorem labels_once (d : clean G) (x : ∀ g, g ∈ G → Fits p N s g) : (labelsOf G).Nodup := by
  induction G with
  | nil => exact .nil
  | cons g G ih =>
    have a := x g (.head _)
    apply List.nodup_append.mpr
    refine ⟨map_once a.image.labels g.c.plane.labels,ih d.2 (fun h m => x h (.tail _ m)),?_⟩
    rintro v l _ r rfl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp l
    obtain ⟨h,m,w⟩ := List.mem_flatMap.mp r
    obtain ⟨j,_,eq⟩ := List.mem_map.mp w
    have b := x h (.tail _ m)
    have z := congrArg p eq
    rw [a.image.ends,b.image.ends] at z
    have t := named_port b (h.c.support j).1
    rw [show h.port (h.c.support j).1 = g.port (g.c.support i).1 from congrArg Prod.fst z] at t
    exact d.1 _ (named_port a _) (all_ports m _ t)

omit [DecidableEq V] in
theorem local_end (d : Fits p N s g) {x : V} {i : g.c.f.Edge}
    (u : meets p (g.key i) x) : ∃ v, g.port v = x ∧ meets g.c.support i v := by
  rw [meets,d.image.ends] at u
  rcases u with rfl|rfl
  · exact ⟨_,rfl,.inl rfl⟩
  exact ⟨_,rfl,.inr rfl⟩

theorem Draw.small (d : Draw p N s G) : Pairs.small p s.live := by
  have nd := labels_once d.disjoint d.atGroup
  have nl (e) (t : e ∈ labelsOf G) : (p e).1 ≠ (p e).2 := by
    obtain ⟨g,m,h⟩ := List.mem_flatMap.mp t
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have w := (d.atGroup _ m).image
    rw [w.ends]
    exact fun e => g.c.loopless _ (w.vertices e)
  refine ⟨_,nd,?_,?_⟩
  · intro x
    by_cases t : 0 < deg p (labelsOf G) x
    · obtain ⟨e,b,j⟩ := edge_at t
      obtain ⟨g,l,r⟩ := List.mem_flatMap.mp b
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp r
      obtain ⟨v,rfl,_⟩ := local_end (d.atGroup _ l) j
      apply by_list (label_nd nd nl _) (P := fun f => f ∈
        (star g.c.support v g.c.edges).map g.key) ⟨_,by rw [List.length_map]; exact g.c.regular _,fun _ q => q⟩
      intro f z
      obtain ⟨m,o⟩ := (star_mem _ _ _ _).mp z
      obtain ⟨h,u,b⟩ := List.mem_flatMap.mp m
      obtain ⟨k,i',rfl⟩ := List.mem_map.mp b
      obtain ⟨y,r,w⟩ := local_end (d.atGroup _ u) o
      obtain rfl := same_group d u l r
      obtain rfl := (d.atGroup _ u).image.vertices r
      exact List.mem_map.mpr ⟨_,(star_mem _ _ _ _).mpr ⟨i',w⟩,rfl⟩
    exact Nat.le_trans (Nat.le_of_not_gt t) (by decide)
  intro e m
  obtain ⟨g,r,i,rfl⟩ := d.active _ m
  exact List.mem_flatMap.mpr ⟨g,r,List.mem_map.mpr ⟨i,g.c.all _,rfl⟩⟩

end Reach.Pairs
