module
public import Reach.RailCharge

@[expose] public section

/-! The active ports of a contour are exactly the tips of its outgoing darts. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

open Contours

theorem labels_once {c : Frame Nat} {A : PredV Nat} (h : Fitted c A) : (labels c).Nodup := by
  have g (b) : ((List.range (c.len b)).map (c.port b)).Nodup := by
    apply map_nd List.nodup_range
    intro i u j v e
    have p := (h.inside b i (List.mem_range.mp u)).2.2
    rw [e] at p
    exact p.symm.trans (h.inside b j (List.mem_range.mp v)).2.2
  refine List.nodup_append.mpr ⟨g _,g _,?_⟩
  rintro x m _ n rfl
  obtain ⟨i,e,rfl⟩ := List.mem_map.mp m
  obtain ⟨j,q,w⟩ := List.mem_map.mp n
  have f := (h.inside true j (List.mem_range.mp q)).2.1
  rw [w,(h.inside false i (List.mem_range.mp e)).2.1] at f
  contradiction

theorem labels_iff {c : Frame Nat} {A : PredV Nat} (h : Fitted c A) :
    n ∈ labels c ↔ A n := by
  refine ⟨?_,labels_all h n⟩
  intro m
  rcases List.mem_append.mp m with e|e <;> obtain ⟨i,u,rfl⟩ := List.mem_map.mp e
  · exact (h.inside false i (List.mem_range.mp u)).1
  exact (h.inside true i (List.mem_range.mp u)).1

theorem pin_spec (h : Inject v) (q : Inject j) (x : Dart (Rail E)) :
    unglued (graph p v j) (areaOf p v j S T k i) (keep p v j (cell v S T k i)) x ↔
    ∃ w, idAt v S T k (site p w) = i ∧ idAt v S T k (site p (twin w)) ≠ i ∧
      Thirds.inner w = x := by
  rw [unglued,areaOf,at_dart h q]
  constructor
  · obtain ⟨w,f⟩ := slots x
    rcases f with rfl|rfl|rfl
    · change cell v S T k i (site p w) = true ∧ keep _ _ _ _ (.inl w) = false → _
      rw [kept_spoke h q]; grind
    · change cell v S T k i (site p w) = true ∧ keep _ _ _ _ (.inl w) = false → _
      rw [kept_spoke h q]; grind
    rw [site_inner]
    change cell v S T k i (site p w) = true ∧ keep _ _ _ _ (.inr w.1) = false → _
    rw [kept_link h q w]
    rintro ⟨t,e⟩
    refine ⟨w,at_cell.mp t,fun a => ?_,rfl⟩
    rw [t,at_cell.mpr a] at e; contradiction
  rintro ⟨w,t,e,rfl⟩
  rw [site_inner]
  refine ⟨at_cell.mpr t,?_⟩
  change keep _ _ _ _ (.inr w.1) = false
  rw [kept_link h q w,at_cell.mpr t,Bool.true_and,Bool.eq_false_iff]
  exact fun f => e (at_cell.mp f)

theorem loc_iff (h : Foil.Table p r u v j S) :
    loc p v j S T k i n ↔ n ∈ (fringe S T k i).map (fun t => tip t.1) := by
  rw [loc,Weld.front,Bay.term,List.mem_map]
  constructor
  · rintro ⟨x,l,rfl⟩
    obtain ⟨w,q,b,rfl⟩ := (pin_spec h.vertex h.name x).mp l
    refine ⟨_,(fringe_spec h _).mpr ⟨w,q,b,rfl⟩,?_⟩
    rw [graph,relabeled,site_inner]; rfl
  rintro ⟨t,m,rfl⟩
  obtain ⟨w,q,b,rfl⟩ := (fringe_spec h _).mp m
  exact ⟨_,(pin_spec h.vertex h.name _).mpr ⟨w,q,b,rfl⟩,
    by rw [graph,relabeled,site_inner]; rfl⟩

variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

theorem fitted (h : i ∈ nodes S (layer S T k)) :
    Fitted (Bay.view (page S T k i)) (loc p v j S T k i) := by
  obtain ⟨_,a⟩ := g.atlas h; exact a.frame

theorem width_le (h : i ∈ nodes S (layer S T k)) :
    Weld.width (page S T k i) ≤ (fringe S T k i).length := by
  rw [Weld.width,←labels_size,←List.length_map (f:=fun t : Foil.Row => tip t.1)]
  exact Same.smaller (labels_once (g.fitted h)) fun _ e =>
    (loc_iff g.tower.table).mp ((labels_iff (g.fitted h)).mp e)
end Base

end Reach.Rails
