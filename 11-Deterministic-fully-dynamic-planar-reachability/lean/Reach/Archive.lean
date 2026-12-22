module
public import Reach.Boxes
public import Reach.Frontier

@[expose] public section

/-! A stored collection with exposed leaf stars. A constructor uses
the previously installed child tables, requiring no trace or chart
hypotheses beyond the region certificates in the panels. -/
namespace Reach.Tape
open Flux Words Ribbons Contours

variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}
    {M : E → Rel Nat} {B W : Nat}

structure Table (M : E → Rel Nat) (B W : Nat) (R : Panel p d r L) where
  small : R.small B
  width : R.count ≤ W
  arcs : List Arc
  ok : Holds p (R.entry M (R.start B W)) arcs

inductive Archive (M : E → Rel Nat) (B W : Nat) : Panel p d r L → Type 1 where
  | leaf {R : Panel p d r L} : Table M B W R → (names : List E) → names = R.edges →
      R.edges.length ≤ 3 → Archive M B W R
  | fork {R : Panel p d r L} {C : Bool → Panel p d r L} : Table M B W R → Union R C → (∀ i, Archive M B W (C i)) → Archive M B W R

namespace Archive
variable (h : Archive M B W R)

def table : Table M B W R :=
  match h with
  | .leaf t _ _ _ => t
  | .fork t _ _ => t

def height {R : Panel p d r L} (h : Archive M B W R) : Nat :=
  match h with
  | .leaf .. => 0
  | .fork _ _ k => max (height (k false)) (height (k true)) + 1

/-- Charge 1 unit per port record and 1 per signed triple.
A separate constant per tree node is accounted for by 'nodes'. -/
def payload {R : Panel p d r L} (h : Archive M B W R) : Nat :=
  match h with
  | .leaf t _ _ _ => t.arcs.length + R.count
  | .fork t _ q => t.arcs.length + R.count + payload (q false) + payload (q true)

def nodes {R : Panel p d r L} (h : Archive M B W R) : Nat :=
  match h with
  | .leaf .. => 1
  | .fork _ _ k => nodes (k false) + nodes (k true) + 1

def leaves {R : Panel p d r L} (h : Archive M B W R) : Nat :=
  match h with
  | .leaf .. => 1
  | .fork _ _ k => leaves (k false) + leaves (k true)

theorem nodes_le : h.nodes + 1 = 2*h.leaves := by
  induction h with
  | leaf => rfl
  | fork _ _ _ ih =>
    rw [nodes,leaves]
    have := ih false; have := ih true
    omega

variable [DecidableEq E]

theorem table_budget (t : Table M B W R) :
    t.arcs.length + R.count ≤ (rate W+1)*R.volume := by
  have le := Nat.le_trans t.ok.length (R.price t.width)
  have := R.pins_in
  rw [Nat.succ_mul]
  omega

theorem charge : h.payload ≤ (h.height+1) * ((rate W+1)*R.volume) := by
  induction h with
  | leaf t =>
    rw [payload,height,Nat.zero_add,Nat.one_mul]
    exact table_budget t
  | @fork R C t z child ih =>
    have part (i : Bool) : (child i).payload ≤
        (max (child false).height (child true).height + 1) * ((rate W+1)*(C i).volume) := by
      exact Nat.le_trans (ih i) (Nat.mul_le_mul_right _ (by cases i <;> omega))
    have l := Nat.add_le_add (part false) (part true)
    rw [← Nat.mul_add,← Nat.mul_add,z.volume] at l
    have k := table_budget t
    rw [payload,height,Nat.succ_mul]
    omega

theorem space : h.payload ≤ (h.height+1) * ((rate W+1)*(2*L.length)) :=
  Nat.le_trans h.charge (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ R.volume_le))

theorem start (M : E → Rel Nat) (o : Oriented p M) (small : R.small B)
    (width : R.perimeter W) (short : R.edges.length ≤ 3)
    (flat : exactGradients p R.edges) (full : Full d L) :
    ∃ t : Table M B W R, Nonempty (Archive M B W R) ∧ t.arcs.length ≤ budget R.count := by
  obtain ⟨u,cert⟩ := realize (star_record R.page flat full (R.real o) (R.below small W))
  let t : Table M B W R := ⟨small,R.from_cut width,u,cert⟩
  exact ⟨t,⟨.leaf t R.edges rfl short⟩,cert.length⟩

theorem install (o : Oriented p M) (small : R.small B) (width : R.perimeter W)
    (union : Union R C) (kids : ∀ i, Archive M B W (C i)) :
    ∃ t : Table M B W R,
      (Archive.fork t union kids).height = max (kids false).height (kids true).height + 1 ∧
        t.arcs.length ≤ budget R.count := by
  have space := union.arenas M small (fun i => (kids i).table.width)
  obtain ⟨u,cert⟩ := rebuild union o space (fun i => (kids i).table.arcs)
    (fun i => (kids i).table.ok)
  exact ⟨⟨small,R.from_cut width,u,cert⟩,rfl,cert.length⟩

end Archive
end Reach.Tape
