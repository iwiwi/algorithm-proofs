module
public import Reach.ConstructNet

@[expose] public section

/-! Index dyadic nodes once in a deterministic ordered map.
The special default at a missing key makes lookup agree even
on arguments outside the tree. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat}

abbrev Pieces := List (Contours.Slice Nat)

variable {L : Pieces}

def tuple (k : Key L) := [k.1.val,k.2.1,k.2.2]

theorem tuple_eq (i j : Key L) : tuple i = tuple j ↔ i = j := by
  simp [tuple,Prod.ext_iff,Fin.ext_iff]

def number (base : Nat) : List (Key L) → Std.TreeMap (List Nat) Nat
  | [] => ∅
  | x::t => (number (base+1) t).insert (tuple x) base

theorem numbers (base : Nat) (A : List (Key L)) (k : Key L) :
    (number base A).getD (tuple k) (base+A.length) = base+A.idxOf k := by
  induction A generalizing base with
  | nil => simp [number]
  | cons x A ih =>
    rw [number,Std.TreeMap.getD_insert,List.idxOf_cons,List.length_cons,
      show base+(A.length+1) = base+1+A.length by omega,ih]
    by_cases e : x = k
    · subst x; simp
    simp [Std.LawfulEqCmp.compare_eq_iff_eq,tuple_eq,e,beq_eq_false_iff_ne.mpr e]
    omega

theorem memory (base : Nat) (A : List (Key L)) :
    (number base A).size ≤ A.length := by
  induction A generalizing base with
  | nil => simp [number]
  | cons x A ih =>
    rw [number,List.length_cons]
    exact Nat.le_trans Std.TreeMap.size_insert_le (Nat.succ_le_succ (ih _))

abbrev Lookup (L : Pieces) := Fin L.length → Dyadic.Cell → Nat

def index (base : Nat) (S : List (Key L)) : Lookup L :=
  let t := number base S
  let endAddr := base+S.length
  fun i x => t.getD (tuple (i,x)) endAddr

theorem eq_index (base : Nat) (L : Pieces) :
    index base (stock L) = reserve base L :=
  funext fun _ => funext fun _ => numbers _ _ _

end Reach.Code
