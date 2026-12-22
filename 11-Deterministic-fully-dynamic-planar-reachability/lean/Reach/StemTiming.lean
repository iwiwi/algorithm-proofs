module
public import Reach.StemIndex

@[expose] public section

/-! All orientation cases use only the two traversal tables, the computed signs and the searchable child intervals. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
variable {W : List Nat}
noncomputable section

def clockRank (A B : State) (T : Tree Bool) (D : Tree Entry) (x y : Nat) :=
  if pre A x < pre A y then
    if par A y = x then first B (real y)
    else insert B (Hub.sign T (pair 0 (pair y x))) (real (findStem A D (y,x))) (ghost y x)
  else if par A x = y then last B (real x) else first B (ghost x y)

def times (A : State) (E : Wave.Arcs) (B : State) : Rank :=
  clockRank A B (answers A E).1 (stems A E)

namespace View
variable (g : View A E)
include g

theorem tick (B : State) (a : Branch A E) : position (times A E B) a = first B (target a) := by
  unfold position times clockRank target nextId
  rcases a.property with m|m
  · have q : child A (src a) (dst a) := m
    rw [ite_eq_left (g.parent_edge q).2.1,ite_eq_left (g.parent_edge q).2.1,ite_eq_left q.2.1]
  have h : ¬ pre A (src a) < pre A (dst a) := Nat.not_lt_of_ge (Nat.le_of_lt m.2.1)
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right (show par A (src a) ≠ dst a from m.2.2)]

theorem timed (B : State) : Timed A E B g.layout.signs (times A E B) := by
  refine ⟨g.tick B,?_,?_⟩
  · intro x y q
    unfold times clockRank
    rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt (g.parent_edge q).2.1)),ite_eq_left q.2.1]
  intro e x s
  unfold plug times clockRank
  have h : pre A (head e) < pre A (tail e) := e.property.2.1
  have k : par A (tail e) ≠ head e := e.property.2.2
  rw [ite_eq_left h,ite_eq_right k,show (tail e,head e) = e.val from rfl,g.foundStem s]
  rfl

end View

end

end Reach.DF
