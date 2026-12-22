module
public import Reach.CodeField

@[expose] public section

/-! Find the two projected ranges on each cross-circle row. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat}

def cross (c : Frame Nat) (l : List Arc) (u : Bool) : Contours.Slice Nat :=
  let v := exposed c l u
  let f := boxes l (localPos (c.port u) v) v.length
  ⟨u,v,fun x => if markedSide c (!u) x then
    [Bands.spanBounds (f x false),Bands.spanBounds (f x true)] else []⟩

theorem cross_eq (g : Fitted c T) (l u) :
    cross c l u = bridge c T (graph l) u (active c T (graph l) u) := by
  classical
  unfold cross bridge
  simp only [exposed_eq g,limits_eq,on_iff g,spanList]

theorem across_ok (g : Drawn c T E) (h : Cert E (graph l) T) (u : Bool) :
    Contours.Plan c T [cross c l u] (c.len u) 2 (betweenSides c T E (!u) u) := by
  classical
  rw [cross_eq g.toFitted]
  refine ⟨?_,?_,?_,?_⟩
  · intro z m
    obtain rfl := List.mem_singleton.mp m
    exact bridge_good (chosen _ _ _ _)
  · have k := no_more (List.range (c.len u)) (fun i => ∃ x, on c T (!u) x ∧
        Path (present l) x (c.port u i))
    simpa [width,bridge,active,present] using k
  · intro x
    by_cases f : on c T (!u) x <;> simp [load,bridge,f,spanList]
  · intro x y
    simpa [Contours.read] using (bridge_reads (x := x) (y := y) g h u)

def diagonalRow (c : Frame Nat) (u : Bool) (b : Block) : Contours.Slice Nat :=
  ⟨u,b.cells,fun x => if markedSide c u x then
    Linear.linearize (c.len u) b.pole b.cells (b.row (c.rank x)) else []⟩

theorem diagonalRow_eq (g : Fitted c T) (u) :
    diagonalRow c u = Contours.row c T u := by
  classical
  funext b
  simp only [diagonalRow,Contours.row,on_iff g]

end Reach.Code
