module
public import Reach.NewGraph

@[expose] public section

/-! Keep the source list for each pivot as the recursion unwinds.
Residual sources are disjoint across the two branches. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat}

abbrev Listing := Block × List Nat

def annotate (n : Nat) (pos : Nat → Nat) :
    Nat → List Arc → List Nat → List Listing → List Listing
  | 0, _, _, t => t
  | k+1, l, v, t =>
    if v.length < 4 then (base l pos v).map (fun b => (b,v)) ++ t
    else
      let o := prepare l pos n v
      (o.c,v) :: (o.d,v) :: annotate n pos k o.left o.r (annotate n pos k o.right o.s t)

theorem annotate_map (n pos k l v t) :
    (annotate n pos k l v t).map Prod.fst = build n pos k l v (t.map Prod.fst) := by
  induction k generalizing l v t with
  | zero => rfl
  | succ k ih =>
    simp only [annotate,build]
    split
    · simp [Function.comp_def]
    simp only [List.map_cons,ih]

theorem annotate_append (n pos k l v t) :
    annotate n pos k l v t = annotate n pos k l v [] ++ t := by
  induction k generalizing l v t with
  | zero => rfl
  | succ k ih =>
    rw [annotate,annotate]
    split
    · simp
    dsimp only
    let o := prepare l pos n v
    rw [ih o.left o.r (annotate _ _ _ _ _ t), ih o.right o.s t,
      ih o.left o.r (annotate _ _ _ _ _ [])]
    simp [o]

def complete (n : Nat) (r : Listing) :=
  Ordered n r.2 ∧ ∀ x, (r.1.row x).isSome = true → x ∈ r.2

def visits (L : List Listing) := (L.map (fun r => r.2.length)).sum

theorem leaf_listing (v : List Nat) (l pos) :
    visits ((base l pos v).map (fun b => (b,v))) = v.length*v.length := by
  have eq (t : Table) : visits (t.map (fun b => (b,v))) = t.length*v.length := by
    induction t with
    | nil => simp [visits]
    | cons b t ih =>
      simp only [visits,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
      omega
  rw [eq,base,List.length_map]

theorem visits_join (L M : List Listing) :
    visits (L++M) = visits L + visits M := by simp [visits]

end Reach.Code
