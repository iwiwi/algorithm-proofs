module
public import Reach.MirrorSignal

@[expose] public section

/-! An explicit hierarchy of vertex sets. The guide has no
reachability tables. It supplies just local geometric witnesses.
The tables are the subject of the repair induction. -/
namespace Reach.Tape
open Flux Ribbons Contours

inductive Layout where
  | leaf (a : Signal Nat)
  | fork (a : Signal Nat) (children : Bool → Layout)

namespace Layout
def area : Layout → Signal Nat
  | .leaf a => a
  | .fork a _ => a
def height : Layout → Nat
  | .leaf _ => 0
  | .fork _ k => max (height (k false)) (height (k true))+1
def leaves : Layout → Nat
  | .leaf _ => 1
  | .fork _ k => leaves (k false) + leaves (k true)

theorem split_eq {a b : Signal Nat} {x y : Bool → Layout}
    (e : fork a x = fork b y) : a = b ∧ ∀ i, x i = y i :=
  ⟨(fork.inj e).1,congrFun (fork.inj e).2⟩

end Layout

variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}
    {M : E → Rel Nat} {B W : Nat} {l : Layout}

def Archive.layout {R : Panel p d r L} (h : Archive M B W R) : Layout :=
  match h with
  | .leaf .. => .leaf R.area
  | .fork _ _ k => .fork R.area (fun i => layout (k i))

theorem Archive.layout_area (h : Archive M B W R) : h.layout.area = R.area := by
  cases h <;> rfl
theorem Archive.layout_size (h : Archive M B W R) :
    h.layout.height = h.height ∧ h.layout.leaves = h.leaves := by
  induction h with
  | leaf => exact ⟨rfl,rfl⟩
  | fork _ _ _ ih =>
    rw [layout,Layout.height,Layout.leaves,(ih false).1,(ih true).1,(ih false).2,(ih true).2]
    exact ⟨rfl,rfl⟩

def Panel.contacts (R : Panel p d r L) (j : Bool) := (R.page.band j).map R.home

def Archive.records {R : Panel p d r L} (h : Archive M B W R) :
    List (List Arc × (Bool → List Nat)) :=
  match h with
  | .leaf t .. => [(t.arcs,R.contacts)]
  | .fork t _ k => (t.arcs,R.contacts)::(records (k false) ++ records (k true))

def reflect (b : Bool) (t : List Arc × (Bool → List Nat)) :=
  (t.1,fun i => orderList b (t.2 i))

variable [DecidableEq E]
inductive Guide (B W : Nat) : Panel p d r L → Layout → Prop where
  | leaf {R : Panel p d r L} : R.small B → R.perimeter W → R.edges.length ≤ 3 →
      exactGradients p R.edges → Guide B W R (.leaf R.area)
  | fork {R : Panel p d r L} {C : Bool → Panel p d r L} {tree : Bool → Layout} : R.small B → R.perimeter W → Union R C →
      (∀ i, Guide B W (C i) (tree i)) → Guide B W R (.fork R.area tree)

theorem Guide.root (g : Guide B W R l) : l.area = R.area := by cases g <;> rfl
theorem Guide.small (g : Guide B W R l) : R.small B := by cases g <;> assumption
theorem Guide.width (g : Guide B W R l) : R.perimeter W := by cases g <;> assumption

theorem Guide.at_leaf {a} (g : Guide B W R (.leaf a)) :
    R.edges.length ≤ 3 ∧ exactGradients p R.edges := by cases g; exact ⟨by assumption,by assumption⟩

theorem Guide.at_fork {a k} (g : Guide B W R (.fork a k)) :
    ∃ C, Union R C ∧ ∀ i, Guide B W (C i) (k i) := by
  cases g with
  | fork _ _ q h => exact ⟨_,q,h⟩

omit [DecidableEq E] in
theorem Union.replace {U : Panel p d r L} {D : Bool → Panel p d r L}
    (z : Union R C) (root : U.area = R.area) (kids : ∀ i, (D i).area = (C i).area) :
    Union U D := by
  constructor
  · intro x
    simp only [Panel.openSet,root,kids]
    exact z.all x
  · intro i j x
    simp only [Panel.openSet,kids]
    exact z.disjoint _ _ _
  · obtain ⟨e,k⟩ := z.connected
    refine ⟨e,?_⟩
    simp only [betweenEdges,oldSet,Panel.keep,root,kids]
    exact k

end Reach.Tape
