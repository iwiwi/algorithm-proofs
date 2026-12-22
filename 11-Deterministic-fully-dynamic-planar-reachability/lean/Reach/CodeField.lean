module
public import Reach.TagSpans

@[expose] public section

/-! Field for positive pairs and the active subsequence at
the opposite boundary. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat}

def field (c : Frame Nat) (l : List Arc) :=
  let a := boxes l (c.port false) (c.len false)
  let b := boxes l (c.port true) (c.len true)
  fun x (s : Bool) => if s then b x else a x

theorem field_ok (g : Drawn c T E) (l : List Arc) :
    Valid (layout c (field c l)) E (graph l) T := by
  refine ⟨fun y _ i u => (g.inside _ _ u).1,g.back,fun y _ => g.sheets _,?_⟩
  intro x y _ _ b
  simp only [layout]
  cases c.side y <;> exact bounds _ _ _ _ _

def markedSide (c : Frame Nat) (u : Bool) (x : Nat) :=
  decide (c.rank x < c.len u ∧ c.port u (c.rank x) = x)

theorem on_iff (g : Fitted c T) : markedSide c u x = true ↔ on c T u x := by
  rw [markedSide,decide_eq_true_eq]
  refine ⟨?_,reverse_index g⟩
  rintro ⟨t,e⟩
  obtain ⟨m,v,_⟩ := g.inside u (c.rank x) t
  rw [e] at m v
  exact ⟨m,v⟩

theorem at_side (g : Fitted c T) :
    region (c.port u) (List.range (c.len u)) x ↔ on c T u x := by
  constructor
  · rintro ⟨i,m,rfl⟩
    have := g.inside u i (List.mem_range.mp m)
    exact ⟨this.1,this.2.1⟩
  intro m
  obtain ⟨t,e⟩ := reverse_index g m
  exact ⟨_,List.mem_range.mpr t,e.symm⟩

def exposed (c : Frame Nat) (l : List Arc) (u : Bool) :=
  let starts := allAt (c.port (!u)) (List.range (c.len (!u)))
  let reach := (forward l starts).owner
  (List.range (c.len u)).filter (fun i => (reach (c.port u i)).isSome)

theorem exposed_eq (g : Fitted c T) (l u) :
    exposed c l u = active c T (graph l) u := by
  classical
  unfold exposed active pick
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,appears (propagate l (startsAt _ _)).2]
  exact exists_congr fun x => and_congr_left (fun _ => at_side g)

end Reach.Code
