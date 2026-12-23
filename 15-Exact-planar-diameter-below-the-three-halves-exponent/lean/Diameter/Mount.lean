module

public import Diameter.AnchorCosts

@[expose] public section

namespace Diameter.Cuts.Frame.Scene

open Names Meter Growth

variable {X U : Type} {b m n N l L R Y s : Nat} {c : Cuts b m} {d : Cuts b n}
  {f : X → Fin b → Int} {w : U → Fin b → Int} {B : Book} {z : Sheets X n}
  (e : Scene X U c d N l) (i : Fin m)

def mount (layout : Envelope.Shared) (y : Targets X) (p : Meter (Program U)) :=
  (Inputs.implement layout (e.a.records y) e.a.want p.out).add (p.work+3)

def mountCost (k Y P slots n : Nat) :=
  1024 * Growth.base (k+Y)^4+3+Inputs.cost k Y P slots n

variable {e i} {y : Targets X} {xs : List X} (a : e.Legal B z f w L R Y s)
  (sorted : Listed c i f xs y) (cap : y.size ≤ N)
include a sorted cap

theorem Legal.whole :
    let z := e.mount (e.a.layout i).out y (direct c i y (e.rows i) (e.columns i))
    e.a.Handles i f w xs z.out 1 ∧
      z.work ≤ mountCost e.a.k Y e.scale.names R y.size := by
  have m := direct_spec (a.data.points sorted) a.data.weightBound (a.left.ok i) (a.right.ok i)
  have id : Scalar (e.a.k+Y) (e.columns i).count 2 :=
    raise (a.costs i).2.2.1 (by decide)
  have h : TermBound (e.a.k+Y) 1 200 1 := by
    simp [TermBound,Growth.base];omega
  obtain ⟨o,b⟩ := Inputs.serve a.data sorted (Nat.lt_of_le_of_lt cap a.rows) m
    (Nat.two_pow_pos _) a.stepFit id (Nat.le_trans (a.right.bound i) a.count) h (by decide)
  refine ⟨o,Nat.add_le_add (Nat.add_le_add_right (a.directFee i y) 3) (Nat.le_trans b ?_)⟩
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (a.right.bound i) _)))) _) _

theorem Legal.monge (inside : ∀ x ∈ xs, (e.classify i).out x) :
    let q := e.heavy i y (e.gaps i).out
    let z := e.mount (e.a.layout i).out y q.build
    e.a.Handles i f w xs z.out (e.scale.bands+e.scale.steps) ∧
      z.work ≤ mountCost e.a.k Y e.scale.names e.scale.options y.size := by
  let q := e.heavy i y (e.gaps i).out
  have m := (a.good sorted inside).real (a.data.points sorted) a.data.weightBound
  have u := (a.costs i).1
  have v := (a.costs i).2.2.2
  have id : Scalar (e.a.k+Y) q.ids 2 := Scalar.prod v u
  obtain ⟨o,b⟩ := Inputs.serve a.data sorted (Nat.lt_of_le_of_lt cap a.rows) m
    a.bands a.space id a.options a.heavyTime (by decide)
  exact ⟨o,Nat.add_le_add (Nat.add_le_add_right (Nat.le_trans q.build_work
    (a.fixed i y)) 3) b⟩

end Diameter.Cuts.Frame.Scene
