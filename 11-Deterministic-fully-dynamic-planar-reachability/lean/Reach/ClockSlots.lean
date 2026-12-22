module
public import Reach.SecondOrder

@[expose] public section

/-! Reserve a block of ranks per event. First and last slots carry tree darts. The positive interior slots are indexed in reverse discovery order of the returns. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

def slot (B : State) (i o : Nat) := i * (B.2 + 2) + o
def first (B : State) (x : Nat) := slot B (pre B x) (B.2+1)
def last (B : State) (x : Nat) := slot B (post B x) 0
def moment (B : State) (b : Bool) (x : Nat) := if b then pre B x else post B x
def bias (B : State) (d : Nat) := B.2 - pre B d
def insert (B : State) (b : Bool) (x d : Nat) := slot B (moment B b x) (bias B d)

structure Timed (A : State) (E : Wave.Arcs) (B : State) (b : Back A E → Bool) (k : Rank) : Prop where
  begin : ∀ a, position k (a : Branch A E) = first B (target a)
  exit : ∀ ⦃x y⦄, child A x y → k y x = last B (real y)
  enter : ∀ ⦃e x⦄, stemOf e x → plug k e = insert B (b e) (real x) (bud e)

namespace Slots
variable {B : State} {i j o p d : Nat}

theorem earlier (h : i < j) (k : o ≤ B.2+1) : slot B i o < slot B j p := by
  have u := Nat.mul_le_mul_right (B.2+2) (show i+1≤j from h)
  rw [Nat.add_mul,Nat.one_mul] at u
  unfold slot; omega

theorem proj (m : slot B i o ≤ slot B j p) (h : p ≤ B.2+1) : i ≤ j :=
  Nat.le_of_not_gt fun u => Nat.not_lt_of_ge m (earlier u h)

theorem equal (h : o ≤ B.2+1) (k : p ≤ B.2+1) (m : slot B i o = slot B j p) :
    i=j ∧ o=p := by
  have a := Nat.le_antisymm (proj (Nat.le_of_eq m) k) (proj (Nat.le_of_eq m.symm) h)
  subst j
  exact ⟨rfl,Nat.add_left_cancel m⟩

theorem first_lt : first B x < first B y ↔ pre B x < pre B y := by
  constructor
  · intro h
    apply Nat.lt_of_le_of_ne (proj (Nat.le_of_lt h) (Nat.le_refl _))
    intro t
    unfold first at h; rw [t] at h; omega
  exact fun h => earlier h (Nat.le_refl _)

theorem first_le : first B x ≤ first B y ↔ pre B x ≤ pre B y := by
  rw [←Nat.not_lt,first_lt,Nat.not_lt]

theorem limit (h : o ≤ B.2+1) :
    first B x < slot B i o ↔ pre B x < i := by
  refine ⟨?_,fun l => earlier l (Nat.le_refl _)⟩
  intro l
  apply Nat.lt_of_le_of_ne (proj (Nat.le_of_lt l) h)
  intro t
  unfold first at l; rw [t] at l
  unfold slot at *; omega

theorem limit_end (h : o ≤ B.2+1) (m : 0 < o) :
    slot B i o ≤ last B y ↔ i < post B y := by
  refine ⟨?_,fun l => Nat.le_of_lt (earlier l h)⟩
  intro l
  apply Nat.lt_of_le_of_ne (proj l (Nat.zero_le _))
  intro t
  unfold last at l; rw [t] at l
  unfold slot at *; omega

theorem last_le : last B x ≤ last B y ↔ post B x ≤ post B y := by
  refine ⟨fun u => proj u (Nat.zero_le _),?_⟩
  intro q
  rcases Nat.lt_or_eq_of_le q with h|h
  · exact Nat.le_of_lt (earlier h (Nat.zero_le _))
  unfold last; rw [h]; exact Nat.le_refl _

theorem bias_le : bias B d ≤ B.2 := Nat.sub_le ..
theorem bias_lt : bias B d < B.2+1 := Nat.lt_succ_of_le bias_le
theorem bias_cap : bias B d ≤ B.2+1 := Nat.le_of_lt bias_lt
theorem bias_pos (h : pre B d < B.2) : 0 < bias B d := Nat.sub_pos_of_lt h

end Slots

end Reach.DF
