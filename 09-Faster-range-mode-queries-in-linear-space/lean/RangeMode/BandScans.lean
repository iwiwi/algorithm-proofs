module

public import RangeMode.BandRoute

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Strip
variable {q : Common} {z : Strip q} {P : Prefixes} {g h k : Nat}

def cells (z : Strip q) := 4*z.cat.words
def space (z : Strip q) := z.cells+z.cells
def side (z : Strip q) (P : Prefixes) (left : Bool) :=
  pack z.cat.words fun e => z.cat.write (z.family P left e)
def both (z : Strip q) (P : Prefixes) :=
  append z.cells (z.side P true) (z.side P false)
def runOne (z : Strip q) (a : Mem) (f : Vec) (left : Bool) (i j e : Nat) :=
  let m := if left then a else view a z.cells
  z.scan (view m (e*z.cat.words)) left i j f
def run (z : Strip q) (a : Mem) (f : Vec) (left : Bool) (i j : Nat) :=
  Work.charge 512 (Meet.race f (z.runOne a f left i j) 4)

theorem run_ok {A : List Nat} {i j : Nat} {a : Mem}
    (hp : q.a.b.Monotone (q.P A)) (hij : i ≤ j) (hj : j < q.Q)
    (hl : z.grid.lost (q.P A) (q.a.b.anchor i) (q.a.b.anchor j) = false)
    (ha : Agrees z.space a (z.both (q.P A))) (f : Vec) (left : Bool) :
    let P := q.P A
    let g := q.a.b.anchor i
    let h := q.a.b.anchor j
    let v := z.run a f left i j
    v.time ≤ 681000000000*q.B ∧
      ∀ k, z.select P (block left i j/z.p.u) k →
        z.grid.mask P true h g k → z.grid.mask P false g h k →
        q.a.free P g k → (q.a.graph P).edge g h k → f k ≤ f v.val := by
  let m := if left then a else view a z.cells
  have hm : Agrees z.cells m (z.side (q.P A) left) := by
    cases left
    · exact right_part ha
    · exact left_part ha
  unfold cells side at hm
  have hh (e : Nat) (he : e < 4) := scan_ok (z := z) (left := left) hp hij hj hl he (pack_at hm he) f
  constructor
  · have ht := total_bound (n := 4) (f := fun e => (z.runOne a f left i j e).time)
      (fun i hi => (hh i hi).1)
    have hb := q.bp
    simp only [run,Work.charge,Meet.race]; omega
  intro k hs hx hy hf hv
  obtain ⟨e,he,hc⟩ := (q.a.edge_iff ..).mp hv
  exact Nat.le_trans ((hh e he).2 k hs hx hf hy hc)
    (Meet.race_ok (n := 4) f (z.runOne a f left i j) (by decide) e he)

end Strip

end RangeMode.Band
