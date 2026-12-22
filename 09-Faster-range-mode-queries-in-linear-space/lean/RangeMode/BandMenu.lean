module

public import RangeMode.BandTrial

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Strip
variable {q : Common} {z : Strip q} {P : Prefixes} {g h k : Nat}

def main (z : Strip q) := q.menuSize+z.fixed
def size (z : Strip q) (A : List Nat) := z.main+z.grid.size (q.P A)
def write (z : Strip q) (A : List Nat) :=
  append z.main (append q.menuSize (q.p.menus (q.P A)) (z.filters (q.P A)))
    (z.grid.writeEngine (q.P A))

def read (z : Strip q) (P : Prefixes) (m : Mem) (left : Bool) (i j : Nat) :=
  let v := z.trial P (view m z.main) (view m q.menuSize) left i j
  (⟨if v.val < q.Q then v.val else 0,v.time+32⟩ : Work Nat)

theorem read_ok {A : List Nat} {m : Mem} {i j : Nat}
    (hn : A.length < q.Q*q.B) (hij : i ≤ j) (hj : j < q.Q)
    (hm : Agrees (z.size A) m (z.write A)) (left : Bool) :
    let P := q.P A
    let v := z.read P m left i j
    v.time ≤ budget q+32 ∧ v.val < q.Q ∧
    ∀ k < z.D, z.select P (block left i j/z.p.u) k → q.a.b.good P i j k →
      Gate.Plan.Top P q.p.d i j k → score P i j k ≤ score P i j v.val := by
  obtain ⟨ht,hv⟩ := trial_ok (z := z) (Thinner.Common.mono (q := q.env) hn) hij hj
    (right_part hm) (right_part (left_part hm)) left
  have hp : 0 < q.Q := Nat.lt_of_lt_of_le q.a.dp q.dq
  dsimp only [read]
  refine ⟨Nat.add_le_add_right ht _,by split <;> omega,?_⟩
  intro k hk hs hg hh
  apply Nat.le_trans (hv _ hk hs hg hh)
  split
  · exact Nat.le_refl _
  · rename_i he
    have hz := Nat.le_trans q.dq (Nat.le_of_not_gt he)
    have hw := Base.rows (p := q.p) (A := A) hn
    unfold Common.P at hz
    unfold Common.P score
    rw [hw.pad _ _ hz,hw.pad _ _ hz]
    exact Nat.zero_le _

end Strip

end RangeMode.Band
