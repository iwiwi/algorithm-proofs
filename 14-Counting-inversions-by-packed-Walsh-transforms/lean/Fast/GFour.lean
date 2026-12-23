module

public import Fast.GCorner

@[expose] public section
namespace Fast.Geo
open Inv Inv.RAM Fast.Tab

def four := solve 1 3 10 false false ▷ solve 0 2 11 true true ▷
  solve 0 3 12 true false ▷ solve 1 2 13 false true

abbrev fourFee := sumFee solveFee (sumFee solveFee (sumFee solveFee solveFee))

theorem four_add : four.addShift :=
  ⟨solve_add ..,solve_add ..,solve_add ..,solve_add ..⟩

structure Four (n r : ℕ) (cols : Bank → Tape) (v : Heap) : Prop where
  points : Count n v r
  le : r ≤ n
  uu : Answers n r 10 (corner r false false (cols 1) (cols 3)) v
  ll : Answers n r 11 (corner r true true (cols 0) (cols 2)) v
  lu : Answers n r 12 (corner r true false (cols 0) (cols 3)) v
  ul : Answers n r 13 (corner r false true (cols 1) (cols 2)) v

variable {n r : ℕ} {cols : Bank → Tape} {m v w : Heap} {p q : Code}

theorem combine {a b : ℕ} (h : Step n p (init n) m v (a*unitTime n))
    (k : Step n q (init n) v w (b*unitTime n)) :
    Step n (p ▷ q) (init n) m w (sumFee a b*unitTime n) :=
  (h.seq k).more (sum_time a b n)

theorem four_run (h : Data n r cols m) :
    ∃ v, Step n four (init n) m v (fourFee*unitTime n) ∧ Four n r cols v := by
  obtain ⟨u,hu,uu,pu⟩ := solve_run (x:=1) (y:=3) (b:=10) h
    (by decide) (by decide) (by decide) false false
  have a := h.keep pu (by decide)
  obtain ⟨z,hz,ll,pz⟩ := solve_run (x:=0) (y:=2) (b:=11) a
    (by decide) (by decide) (by decide) true true
  have c := a.keep pz (by decide)
  obtain ⟨y,hy,lu,py⟩ := solve_run (x:=0) (y:=3) (b:=12) c
    (by decide) (by decide) (by decide) true false
  have d := c.keep py (by decide)
  obtain ⟨v,hv,ul,pv⟩ := solve_run (x:=1) (y:=2) (b:=13) d
    (by decide) (by decide) (by decide) false true
  have e := d.keep pv (by decide)
  refine ⟨v,combine hu (combine hz (combine hy hv)),e.points,e.le,?_,?_,?_,ul⟩
  · apply Answers.keep (hp:=pv) _ (by decide) (by decide)
    apply Answers.keep (hp:=py) _ (by decide) (by decide)
    exact uu.keep pz (by decide) (by decide)
  · apply Answers.keep (hp:=pv) _ (by decide) (by decide)
    exact ll.keep py (by decide) (by decide)
  exact lu.keep pv (by decide) (by decide)

def included (r : ℕ) (cols : Bank → Tape) (j : ℕ) :=
  corner r false false (cols 1) (cols 3) j + corner r true true (cols 0) (cols 2) j -
    corner r true false (cols 0) (cols 3) j - corner r false true (cols 1) (cols 2) j

def query := E.read 4 base + cur
def combineE := high 10 query + high 11 query - high 12 query - high 13 query
def packOut : Code :=
  .repeat 1 (E.reg 0 - E.read 4 base) (.store 5 cur combineE)

theorem output_add : packOut.addShift := by
  have h : query.addShift := ⟨room_add,trivial⟩
  exact ⟨⟨trivial,room_add⟩,trivial,⟨⟨high_add h _,high_add h _⟩,high_add h _⟩,high_add h _⟩

end Fast.Geo
