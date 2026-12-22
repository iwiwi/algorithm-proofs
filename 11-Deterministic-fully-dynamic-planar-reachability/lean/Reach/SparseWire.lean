module
public import Reach.Transpose

@[expose] public section

/-! Sparse emission of all signed links. The reference
Cartesian-product loop is used only in the proof. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat}
variable {R : List Record}

abbrev dataList (R : List Record) := R.map Record.data

def corresponding (R : List Record) (i : Fin (dataList R).length) : Record :=
  R.get ⟨i.val,by simpa [dataList] using i.isLt⟩

theorem matchesList (R : List Record) (i : Fin (dataList R).length) :
    (dataList R).get i = (corresponding R i).data := by
  simp [dataList,corresponding]

theorem corresponding_in (R : List Record) (i : Fin (dataList R).length) :
    corresponding R i ∈ R := List.get_mem _ _

def activeRows (R : List Record) (i : Fin (dataList R).length) :=
  (corresponding R i).sources

theorem charges (R : List Record) :
    ((List.finRange (dataList R).length).map (fun i => (activeRows R i).length)).sum =
    tries R := by
  unfold tries
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [dataList]
  intro i h t
  simp [dataList,activeRows,corresponding,request]

def links (c : Frame Nat) (R : List Record) (a : Nat) (d : Publish.Layout Nat) :=
  byCol (toBlock c (dataList R) a d) (activeRows R) (List.finRange (dataList R).length)

theorem rows (w : ∀ z, z ∈ R → Fits c z) (i : Fin (dataList R).length) :
    (activeRows R i).Sublist (labels c) :=
  (w _ (corresponding_in _ i)).1

theorem less (w : ∀ z, z ∈ R → Fits c z) (a d) :
    (links c R a d).length ≤ (terminals c (dataList R) a d).length :=
  fewer (fun i _ => rows w i) _

theorem link_status (w : ∀ z, z ∈ R → Fits c z) (a d e) :
    e ∈ links c R a d ↔ e ∈ terminals c (dataList R) a d := by
  apply same (f:=toBlock c (dataList R) a d) (fun i _ => rows w i)
  intro i _ x h
  have miss : ((dataList R).get i).bands x = [] := by
    rw [matchesList]
    exact (w _ (corresponding_in _ _)).2 _ h
  rw [toBlock,miss,List.flatMap_nil]

end Reach.Code
