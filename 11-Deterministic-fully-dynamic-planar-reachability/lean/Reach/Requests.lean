module
public import Reach.Catalog

@[expose] public section

/-! Enumerate the source lists of the complete two-circle plan. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat}

def over (c : Frame Nat) (l : List Arc) (u : Bool) : Record :=
  ⟨cross c l u,(List.range (c.len (!u))).map (c.port (!u))⟩

theorem over_correct (c l u) : Fits c (over c l u) := by
  refine ⟨sublabels (all_positions _),?_⟩
  intro x m
  have d : ¬markedSide c (!u) x = true := by
    intro t
    obtain ⟨a,b⟩ := of_decide_eq_true t
    exact m (List.mem_map.mpr ⟨_,List.mem_range.mpr a,b⟩)
  simp [over,cross,d]

def side (c : Frame Nat) (l : List Arc) (u : Bool) :=
  let m := c.len u
  let A := annotate m (c.port u) (Same.depth m+1) l (List.range m) []
  A.map (catalog c u)

def request (z : Record) := z.sources.length

def tries (r : List Record) := (r.map request).sum

theorem catalog_sum (c u) (r : List Listing) :
    tries (r.map (catalog c u)) = visits r := by
  simp [tries,visits,catalog,request,Function.comp_def]

theorem side_exact (c l u) : (side c l u).map Record.data = within c l u := by
  unfold within tabulate side
  dsimp only
  rw [show (build (c.len u) (c.port u) (Same.depth (c.len u)+1) l (List.range (c.len u)) []) =
      _ from (annotate_map _ _ _ _ _ []).symm]
  simp only [List.map_map]; rfl

theorem side_cost (g : Drawn c T E) (h : Cert E (graph l) T) (u) :
    (∀ z, z ∈ side c l u → Fits c z) ∧
    tries (side c l u) ≤ (8*(c.len u).log2+16)*(3*c.len u) := by
  obtain ⟨p,q⟩ := listings (k:=Same.depth (c.len u)+1) (l:=l) (sourceRows g h u)
    (fun _ _ _ _ => Iff.rfl) (all_positions _) (by simp)
  constructor
  · intro z m
    obtain ⟨_,b,rfl⟩ := List.mem_map.mp m
    exact catalog_correct (p _ b)
  have := scan_bound q
  rw [List.length_range] at this
  unfold side
  dsimp only
  rw [catalog_sum]
  exact this

def raw (c : Frame Nat) (l : List Arc) :=
  (side c l false ++ side c l true) ++ [over c l false,over c l true]

def instructions (c : Frame Nat) (l : List Arc) :=
  (raw c l).filter (fun z => decide (0 < z.data.cells.length))

theorem copies (c l) : (instructions c l).map Record.data = slices c l := by
  have e : (raw c l).map Record.data = ranges c l := by
    simp [raw,ranges,side_exact,over]
  rw [slices,clean,← e,List.filter_map]
  rfl

end Reach.Code
