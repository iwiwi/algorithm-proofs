module
public import Reach.Descend
public import Reach.Expansion

@[expose] public section

/-! Accounting for the whole query. A list append/flatMap is charged
by input and output volumes. A membership in a represented area,
a physical edge lookup, or a sparse search touch is a primitive here. -/
namespace Reach.Tape.Archive
open Flux Ribbons Contours Signs Sparse

variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {M : E → Rel Nat} {B W : Nat}

def localWork (s : Sources p M) (x y : Nat) {R : Panel p d r L} (h : Archive M B W R) :
    Nat :=
  match h with
  | .leaf t l _ _ =>
    3 + if occupied R x y then 2*l.length + (l.flatMap s.arcs).length else t.arcs.length
  | .fork (C := C) t _ a =>
    3 + if occupied R x y then 8*(C false).count +
        (blend (strips R C s) (fun i => (a i).openList s x y)).length +
        (localWork s x y (a false) + localWork s x y (a true))
      else t.arcs.length

def visitsMax (z : Nat) := 1 + 4*z
def sizeMax (z W : Nat) := visitsMax z * perNode W
def workMax (z W : Nat) := 3 + 8*W + 2*sizeMax z W
def serviceMax (z W : Nat) := visitsMax z * workMax z W + (1+4*sizeMax z W)

theorem maximum (h w : Nat) : perNode w ≤ sizeMax h w := by
  unfold sizeMax visitsMax; rw [Nat.add_mul,Nat.one_mul]; omega

theorem visit_bound (h : Archive M B W R) (x y : Nat) :
    h.visits x y ≤ visitsMax h.height := by
  have t : weight R x y ≤ 2 := by
    unfold weight; cases R.area x <;> cases R.area y <;> decide
  have z := h.paths x y
  rw [bill,Nat.mul_one] at z
  have := Nat.mul_le_mul_left (2*h.height) t
  unfold visitsMax; omega

theorem size_bound (h : Archive M B W R) (s : Sources p M) (x y : Nat) :
    (h.openList s x y).length ≤ sizeMax h.height W := by
  have t : weight R x y ≤ 2 := by
    unfold weight; cases R.area x <;> cases R.area y <;> decide
  refine Nat.le_trans (h.cost s x y) (Nat.mul_le_mul_right _ ?_)
  have := Nat.mul_le_mul_left (2*h.height) t
  unfold visitsMax; omega

theorem local_charge (h : Archive M B W R) (s : Sources p M) (x y z : Nat)
    (lim : h.height ≤ z) :
    h.localWork s x y ≤ h.visits x y * workMax z W := by
  have limit := maximum z W
  have entire := h.size_bound s x y
  have size : sizeMax h.height W ≤ sizeMax z W := by
    apply Nat.mul_le_mul_right; unfold visitsMax; omega
  have main := Nat.le_trans entire size
  clear entire size
  induction h with
  | @leaf R t l eq micro =>
    subst l
    have c := short t
    rw [visits,Nat.one_mul,localWork]
    rw [openList] at main
    have := show 6 ≤ perNode W by unfold perNode; omega
    unfold workMax
    split <;> split at main <;> omega
  | @fork R C t u kids ih =>
    rw [height] at lim
    have a := ih false (by omega) (Nat.le_trans ((kids false).size_bound s x y)
      (Nat.mul_le_mul_right _ (show visitsMax (kids false).height ≤ visitsMax z by
        unfold visitsMax; omega)))
    have b := ih true (by omega) (Nat.le_trans ((kids true).size_bound s x y)
      (Nat.mul_le_mul_right _ (show visitsMax (kids true).height ≤ visitsMax z by
        unfold visitsMax; omega)))
    have c := short t
    have k := (kids false).table.width
    rw [visits,localWork]
    rw [openList] at main
    cases e : occupied R x y
    · simp only [Bool.false_eq_true, ite_false,Nat.one_mul]
      unfold workMax; omega
    · rw [ite_eq_left rfl,ite_eq_left rfl,Nat.add_mul,Nat.one_mul,Nat.add_mul]
      rw [e,ite_eq_left rfl] at main
      unfold workMax at *
      omega

variable (h : Archive M B W R) (s : Sources p M) (x y : Nat)

def evaluate : Bool := (run (h.openList s x y) x).seen y

def service : Nat := h.localWork s x y +
  ((load (h.openList s x y)).pushes + (run (h.openList s x y) x).spent)

theorem cost_all : h.service s x y ≤ serviceMax h.height W := by
  apply Nat.add_le_add
  · exact Nat.le_trans (h.local_charge s x y _ (Nat.le_refl _))
      (Nat.mul_le_mul_right _ (h.visit_bound x y))
  · exact Nat.le_trans (checked _ _).1
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (h.size_bound s x y)) _)

theorem addresses : supports (plain (graph (h.openList s x y))) (fun v => v < addr B W B) := by
  intro a b e
  obtain ⟨l,r'⟩ := (h.walk s x y).used a b e
  exact ⟨R.bounded h.table.small l,R.bounded h.table.small r'⟩

theorem solve (a : R.openSet x) (b : R.openSet y) :
    h.evaluate s x y = true ↔ Path (R.relation M) x y := by
  exact ((checked _ _).2 _).trans
    ((h.walk s x y).exactOn _ _ (.inr ⟨.inl rfl,a⟩) (.inr ⟨.inr rfl,b⟩)).symm

theorem serve {V : Type} {G : Rel V} {rep : V → Nat} {home : Nat → V}
    (exp : Expansion G (R.relation M) rep home) (all : ∀ v, R.openSet (rep v)) (u v : V) :
    h.service s (rep u) (rep v) ≤ serviceMax h.height W ∧
    (h.evaluate s (rep u) (rep v) = true ↔ Path G u v) :=
  ⟨h.cost_all s _ _, (h.solve s _ _ (all u) (all v)).trans (exp.iff u v).symm⟩

end Reach.Tape.Archive
