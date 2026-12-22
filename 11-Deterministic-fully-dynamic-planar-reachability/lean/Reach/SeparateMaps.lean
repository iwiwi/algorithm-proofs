module
public import Reach.Shadow

@[expose] public section

/-! Disjoint connected components are enough. All induced edges and
the disjointness of the old labels are proved from unrestricted walks. -/
namespace Reach.Wagner
open Flux Tape
variable {V : Type} {G : Rel V} {n : Nat} {u v x y : V}

theorem out_walk (b : both G) (e : endAt G x) (p : Path G x y) : endAt G y := by
  cases p with
  | nil => exact e
  | step _ h => exact b.at_right h

theorem in_component (p : Path G x y) :
    Within G (Path G x) x y := by
  induction p with
  | nil => exact .nil
  | step t q ih => exact ih.step ⟨t,t.step q,q⟩

theorem component_region (b : both G) (x : V) : region G (Path G x) := by
  intro u v l r
  exact ((b.on _).rev (in_component l)).trans (in_component r)

theorem at_on_iff (G : Rel V) {u v : V} :
    endAt (onSet G (Path G u)) v ↔ endAt G v ∧ Path G u v := by
  constructor
  · rintro ⟨y,r,_,e⟩; exact ⟨⟨y,e⟩,r⟩
  rintro ⟨⟨y,e⟩,p⟩
  exact ⟨y,p,p.step e,e⟩

theorem at_off_iff (q : both G) {u v : V} :
    endAt (onSet G (fun w => ¬Path G u w)) v ↔ endAt G v ∧ ¬Path G u v := by
  constructor
  · rintro ⟨y,r,_,e⟩; exact ⟨⟨y,e⟩,r⟩
  rintro ⟨⟨y,e⟩,p⟩
  exact ⟨y,p,fun t => p (t.step (q e)),e⟩

def DrawConnected (V : Type) :=
  ∀ G : Rel V, both G → clean G → allowed G → linked G →
    (∃ x, endAt G x) → Nonempty (Drawing G)

def depicts (G : Rel (Fin n)) (l : List (Pairs.Raw n)) :=
  (l.flatMap Pairs.Raw.names).Nodup ∧
  (∀ v, v ∈ l.flatMap Pairs.Raw.names ↔ endAt G v) ∧
  ∀ x y, G x y ↔ ∃ a, a ∈ l ∧ a.arc x y

theorem enumerate_components (draw : DrawConnected (Fin n)) (G : Rel (Fin n))
    (s : both G) (k : clean G) (a : allowed G) : ∃ l, depicts G l := by
  by_cases non : ∃ x, endAt G x
  · obtain ⟨x,m⟩ := non
    let P := Path G x
    let H := onSet G P
    let R := onSet G (fun y => ¬P y)
    obtain ⟨d⟩ := draw H (s.on _) (fun _ h => k _ h.2.2)
      (a.sub (fun _ _ e => e.2.2)) (region_linked (component_region s x))
      ⟨x,(at_on_iff G).mpr ⟨m,.nil⟩⟩
    obtain ⟨b,w,l⟩ := d.raw
    have hit (v) : v ∈ b.names ↔ endAt G v ∧ P v := (w v).trans (at_on_iff G)
    obtain ⟨tail,z,r,e⟩ := enumerate_components draw R (s.on _) (fun _ h => k _ h.2.2)
      (a.sub (fun _ _ t => t.2.2))
    have rest (v) : v ∈ tail.flatMap Pairs.Raw.names ↔ endAt G v ∧ ¬P v :=
      (r v).trans (at_off_iff s)
    refine ⟨b::tail,?_,?_,?_⟩
    · rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨map_nd b.sphere.vertices.unique
        (fun _ _ _ _ f => b.inject f),z,?_⟩
      rintro u p _ q rfl
      exact ((rest _).mp q).2 ((hit _).mp p).2
    · intro v
      rw [List.flatMap_cons,List.mem_append,hit,rest]
      exact ⟨fun t => t.elim And.left And.left,fun h =>
        (Classical.em (P v)).imp (fun u => ⟨h,u⟩) (fun u => ⟨h,u⟩)⟩
    intro u v
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,l,←e]
    refine ⟨fun edge => ?_,fun t => t.elim (fun h => h.2.2) (fun h => h.2.2)⟩
    by_cases p : P u
    · exact .inl ⟨p,p.step edge,edge⟩
    exact .inr ⟨p,fun t => p (t.step (s edge)),edge⟩
  refine ⟨[],List.nodup_nil,?_,?_⟩
  · intro x
    simp only [List.flatMap_nil,List.not_mem_nil,false_iff]
    exact fun h => non ⟨x,h⟩
  intro u v
  exact ⟨fun e => (non ⟨u,v,e⟩).elim,fun ⟨_,m,_⟩ => nomatch m⟩
termination_by size (endAt G)
decreasing_by
  exact size_lt (fun _ t => ((at_off_iff s).mp t).1)
    ⟨x,m,fun t => ((at_off_iff s).mp t).2 .nil⟩

theorem spheres_of_connected (d : ∀ n, DrawConnected (Fin n)) :
    Pairs.SurfaceFromPlanarity := by
  intro n X a
  obtain ⟨l,z,_,h⟩ := enumerate_components (d n) (ground X) (ground_both X) (ground_clean X)
    (ground_allowed a)
  exact ⟨l,z,fun u v t => (show Model.undirected X u v ↔ ground X u v from ⟨And.intro t,And.right⟩).trans (h u v)⟩

end Reach.Wagner
