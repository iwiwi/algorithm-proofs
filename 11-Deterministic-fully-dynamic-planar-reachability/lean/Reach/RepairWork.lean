module
public import Reach.Successive
public import Reach.FreshTable

@[expose] public section

/-! Charges for interval summaries read and written in an update.
A reuse handle takes one visit. It imports an unchanged subtree with
only an optional reversal of the contact lists. -/
namespace Reach.Tape
open Flux Contours Ribbons
abbrev Entries := List (List Arc × (Bool → List Nat))
abbrev Cache := Layout → Entries → Prop
variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}
    {M : E → Rel Nat} {B W : Nat} {bank : Cache} {fee nodes cost : Nat}

def itemMax (W : Nat) := budget W + W + 1

theorem item_le (R : Panel p d r L) (t : Table M B W R) : itemCost R t ≤ itemMax W :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.le_trans t.ok.length (budget_mono t.width)) t.width) _

inductive Repair (bank : Cache) : {R : Panel p d r L} →
    Archive M B W R → Nat → Nat → Nat → Prop where
  | share {R : Panel p d r L} (h : Archive M B W R) (b : Bool) (old : Entries) :
      bank h.layout old → h.records = old.map (reflect b) → Repair bank h 0 1 0
  | leaf {R : Panel p d r L} (t : Table M B W R) (l : List E) (eq : l = R.edges) (tiny : R.edges.length ≤ 3)
      (made : ∃ b, LeafMade t b) :
      Repair bank (.leaf t l eq tiny) 1 1 (itemCost R t + l.length)
  | bind {R : Panel p d r L} {C : Bool → Panel p d r L} (t : Table M B W R) (join : Union R C) (child : ∀ i, Archive M B W (C i))
      {n visit charge : Bool → Nat} (made : ∃ b, ForkMade t join child b) :
      (∀ i, Repair bank (child i) (n i) (visit i) (charge i)) →
      Repair bank (.fork t join child) (n false + n true + 1)
        (visit false + visit true + 1)
        (charge false + charge true + itemCost R t +
         itemCost (C false) (child false).table + itemCost (C true) (child true).table)

theorem Repair.charges {h : Archive M B W R} (q : Repair bank h fee nodes cost) :
    nodes ≤ 2*fee + 1 ∧ cost ≤ fee*(3*itemMax W+3) := by
  induction q with
  | share => simp
  | @leaf R t l eq tiny _ =>
    have u := item_le R t
    subst l; omega
  | @bind R C t join child n visit charge _ _ ih =>
    have v := item_le R t
    have a := item_le _ (child false).table
    have b := item_le _ (child true).table
    have := ih false
    have := ih true
    rw [Nat.succ_mul (n false+n true),Nat.add_mul (n false) (n true)]
    omega

end Reach.Tape
