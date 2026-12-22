module
public import Reach.OpenNode

@[expose] public section

/-! Recursive opening of just the two requested paths, with all
sibling records reused. Actual list concatenation and explicit bounds
on the number of hierarchy visits and output triples. -/
namespace Reach.Tape
open Flux Ribbons Contours Signs

variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}
    {M : E → Rel Nat} {B W : Nat}

def askFor (x y z : Nat) := z = x ∨ z = y
def occupied (R : Panel p d r L) (x y : Nat) := R.area x || R.area y
def weight (R : Panel p d r L) (x y : Nat) :=
  (R.area x).toNat + (R.area y).toNat

theorem zero_query {x y : Nat} (off : occupied R x y = false) :
    ∀ v, askFor x y v → ¬R.openSet v := by
  rintro _ (rfl|rfl) <;> simp [occupied] at off <;> simp [Panel.openSet,off]

theorem positive {x y : Nat} (on : occupied R x y = true) :
    0 < weight R x y := by
  cases e : R.area x <;> cases t : R.area y <;> simp [weight,occupied,e,t] at *

theorem vertex_add (z : Union R C) (x : Nat) :
    ((C false).area x).toNat + ((C true).area x).toNat = (R.area x).toNat := by
  have all : R.area x = true ↔ (C false).area x = true ∨ (C true).area x = true := by
    rw [← show R.openSet x ↔ R.area x = true from Iff.rfl, z.all]
    constructor
    · rintro ⟨i,t⟩; cases i; exact .inl t; exact .inr t
    · exact fun t => t.elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)
  have ne : (C false).area x = true → (C true).area x ≠ true :=
    fun l h => Bool.false_ne_true (z.disjoint _ _ _ l h)
  cases a : (C false).area x <;> cases b : (C true).area x <;>
    cases c : R.area x <;> simp [a,b,c] at all ne ⊢

theorem weight_sum (z : Union R C) (x y : Nat) :
    weight (C false) x y + weight (C true) x y = weight R x y := by
  unfold weight
  have := vertex_add z x
  have := vertex_add z y
  omega

def bill (levels members rate : Nat) := (1 + 2*levels*members)*rate
def perNode (W : Nat) := budget W + 2*W + 6

theorem one_bill (h n a : Nat) : a ≤ bill h n a := by
  rw [bill,Nat.add_mul,Nat.one_mul]
  exact Nat.le_add_right _ _

theorem bill_add {x y n a b t c d v : Nat}
    (join : x+y = n) (on : 0 < n)
    (l : c ≤ bill a x t) (r : d ≤ bill b y t) (small : v ≤ t) :
    v + (c+d) ≤ bill (max a b + 1) n t := by
  have k : 2*a*x ≤ 2*max a b*x :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
  have q : 2*b*y ≤ 2*max a b*y :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  have both : 2*a*x + 2*b*y ≤ 2*max a b*n := by
    rw [← join,Nat.mul_add]
    exact Nat.add_le_add k q
  exact Nat.le_trans (Nat.add_le_add small (Nat.add_le_add l r)) (by
    unfold bill
    rw [← Nat.add_mul,Nat.add_comm t,← Nat.succ_mul]
    apply Nat.mul_le_mul_right
    rw [Nat.mul_succ,Nat.add_mul]
    omega)

namespace Archive

def openList (s : Sources p M) (x y : Nat) {R : Panel p d r L} (h : Archive M B W R) :
    List Arc :=
  match h with
  | .leaf t names _ _ => if occupied R x y then names.flatMap s.arcs else t.arcs
  | .fork (C := C) t _ a =>
    if occupied R x y then blend (strips R C s) (fun b => openList s x y (a b))
    else t.arcs

def visits (x y : Nat) {R : Panel p d r L} (h : Archive M B W R) : Nat :=
  match h with
  | .leaf .. => 1
  | .fork _ _ a =>
    if occupied R x y then 1 + (visits x y (a false) + visits x y (a true))
    else 1

variable (h : Archive M B W R) (s : Sources p M) (x y : Nat)

theorem walk : Good R M B W (askFor x y) (h.openList s x y) := by
  induction h with
  | @leaf R t names eq small =>
    subst names
    rw [openList]
    cases e : occupied R x y
    · exact closed t (zero_query e)
    · exact tiny s
  | @fork R C t z kids ih =>
    rw [openList]
    cases e : occupied R x y
    · exact closed t (zero_query e)
    · exact opened z t.small s ih

theorem paths : h.visits x y ≤ bill h.height (weight R x y) 1 := by
  induction h with
  | leaf => exact one_bill _ _ _
  | @fork R C t z kids ih =>
    rw [visits]
    cases e : occupied R x y
    · exact one_bill _ _ _
    · exact bill_add (weight_sum z x y) (positive e) (ih false) (ih true) (Nat.le_refl 1)

theorem short {R : Panel p d r L} (t : Table M B W R) :
    t.arcs.length ≤ perNode W := by
  have k := Nat.le_trans t.ok.length (budget_mono t.width)
  unfold perNode
  omega

theorem cost : (h.openList s x y).length ≤ bill h.height (weight R x y) (perNode W) := by
  induction h with
  | @leaf R t names eq micro =>
    subst names
    rw [openList]
    apply Nat.le_trans _ (one_bill _ _ _)
    cases e : occupied R x y
    · exact short t
    · have bound : (R.direct s).length ≤ 2*R.edges.length :=
        flat_bound _ _ _ (fun e _ => s.pair e)
      change (R.direct s).length ≤ _
      unfold perNode
      omega
  | @fork R C t z kids ih =>
    rw [openList]
    cases e : occupied R x y
    · exact Nat.le_trans (short t) (one_bill _ _ _)
    · rw [ite_eq_left rfl,blend,List.length_append,List.length_append]
      refine bill_add (weight_sum z x y) (positive e) (ih false) (ih true) ?_
      have a := strip_count R C s
      have b := (kids false).table.width
      unfold perNode; omega

end Archive
end Reach.Tape
