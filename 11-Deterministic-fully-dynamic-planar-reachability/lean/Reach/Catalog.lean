module
public import Reach.VisitCost

@[expose] public section

/-! Associate to each slice an ordered sublist of possible
sources. Its complement has no requests at that slice. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat}

theorem suborder (h : v.Pairwise (· < ·)) (g : w.Pairwise (· < ·)) (r : v ⊆ w) :
    v.Sublist w := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact .slnil
    | cons x u => exact False.elim (List.not_mem_nil (r (.head _)))
  | cons x w ih =>
    obtain ⟨xw,b⟩ := List.pairwise_cons.mp g
    by_cases m : x ∈ v
    · cases v with
      | nil => contradiction
      | cons y v =>
        obtain ⟨yv,a⟩ := List.pairwise_cons.mp h
        have e : y = x := by
          by_cases eq : y = x
          · exact eq
          have := xw y ((List.mem_cons.mp (r (.head _))).resolve_left eq)
          have := yv x ((List.mem_cons.mp m).resolve_left (Ne.symm eq))
          omega
        subst y
        apply List.Sublist.cons_cons
        apply ih a b
        intro y k
        exact (List.mem_cons.mp (r (.tail _ k))).resolve_left (Nat.ne_of_gt (yv _ k))
    apply List.Sublist.cons
    apply ih h b
    exact fun _ k => (List.mem_cons.mp (r k)).resolve_left (fun e => m (e ▸ k))

theorem sublabels (q : Ordered (c.len u) v) : (v.map (c.port u)).Sublist (labels c) := by
  have r := suborder q.sorted (List.pairwise_lt_range (n:=c.len u))
    (fun _ m => List.mem_range.mpr (q.valid _ m))
  apply (r.map _).trans
  cases u
  · exact List.sublist_append_left _ _
  exact List.sublist_append_right _ _

structure Record where
  data : Contours.Slice Nat
  sources : List Nat

def Fits (c : Frame Nat) (z : Record) :=
  z.sources.Sublist (labels c) ∧ ∀ x, x ∉ z.sources → z.data.bands x = []

def catalog (c : Frame Nat) (u : Bool) (e : Listing) : Record :=
  ⟨diagonalRow c u e.1,e.2.map (c.port u)⟩

theorem catalog_correct {e : Listing} (d : complete (c.len u) e) :
    Fits c (catalog c u e) := by
  refine ⟨sublabels d.1,?_⟩
  intro x m
  have a : ¬(markedSide c u x = true ∧ (e.1.row (c.rank x)).isSome = true) := by
    rintro ⟨t,j⟩
    exact m (List.mem_map.mpr ⟨_,d.2 _ j,(of_decide_eq_true t).2⟩)
  simp only [catalog,diagonalRow,Linear.linearize]
  split
  · split <;> grind
  rfl

end Reach.Code
