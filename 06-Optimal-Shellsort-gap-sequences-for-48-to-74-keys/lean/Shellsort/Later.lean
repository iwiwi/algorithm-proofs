module

public import Shellsort.Marked

/-! Actual insertion costs of the last three passes along a path of ranks. -/

@[expose] public section
namespace Shellsort.Rank

variable {x : List Nat} {t p h : Nat} {M N : Mark}

def tailPaid (x : List Nat) (t : Nat) :=
  let y := (pass x 9).1
  let z := (pass y 7).1
  paid y 7 t + (paid z 4 t + paid (pass z 4).1 1 t)

theorem tail_zero (x : List Nat) : tailPaid x 0 = 0 := by simp [tailPaid,paid]

theorem tail_full (hx : Input 48 x) :
    (pass x 9).2 + tailPaid x 48 = cost x [9,7,4,1] := by
  have ht := after hx (h:=9) (by decide)
  have hu := after ht (h:=7) (by decide)
  have hv := after hu (h:=4) (by decide)
  simp only [tailPaid,paid_full ht (by decide : 0 < 7),paid_full hu (by decide : 0 < 4),
    paid_full hv (by decide : 0 < 1),cost,Nat.add_zero]

theorem convey (hx : Input 48 x) (hp : p < 48) (ht : key x p = t)
    (hh : 0 < h) (hn : h ≤ 48) (hm : Agree (below x (t+1)) M) :
    let q := tip h (counts h M) (p%h)
    q < 48 ∧ key (pass x h).1 q = t ∧
    Agree (below (pass x h).1 (t+1)) (packed h (counts h M)) ∧
    paid x h (t+1) = paid x h t + fee h M p := by
  dsimp only
  have ha := moves hx hh hn hp ht
  simp only [tip,counts_congr hm hh (Nat.mod_lt p hh)] at ha
  refine ⟨ha.1,ha.2,?_,?_⟩
  · intro j hj
    rw [image hx hh _ j hj,packed,packed,counts_congr hm hh (Nat.mod_lt _ hh)]
  · rw [paid_add hx hp ht,fee_congr hm hh hp]

theorem tail_add (hx : Input 48 x) (hp : p < 48) (ht : key x p = t) :
    tailPaid x (t+1) = tailPaid x t + later (counts 9 (below x (t+1))) (p%9) := by
  have a := convey hx hp ht (by decide : 0 < 9) (by decide) (M:=below x (t+1))
    (fun _ _ => rfl)
  have hy := after hx (h:=9) (by decide)
  have b := convey hy a.1 a.2.1 (by decide : 0 < 7) (by decide) a.2.2.1
  have hz := after hy (h:=7) (by decide)
  have c := convey hz b.1 b.2.1 (by decide : 0 < 4) (by decide) b.2.2.1
  have hw := after hz (h:=4) (by decide)
  have e := convey hw c.1 c.2.1 (by decide : 0 < 1) (by decide) c.2.2.1
  simp only [tailPaid,b.2.2.2,c.2.2.2,e.2.2.2,later]
  omega

theorem later_congr {a b : Counts} (he : ∀ r < 9, a r = b r) {r : Nat} (hr : r < 9) :
    later a r = later b r := by
  have hm : packed 9 a = packed 9 b := by
    funext j
    rw [packed,packed,he _ (Nat.mod_lt _ (by decide))]
  have ht : tip 9 a r = tip 9 b r := by rw [tip,tip,he _ hr]
  simp only [later,hm,ht]

end Shellsort.Rank
