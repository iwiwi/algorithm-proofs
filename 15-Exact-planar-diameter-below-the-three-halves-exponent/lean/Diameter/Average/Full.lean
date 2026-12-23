module

public import Diameter.Average.Origin

@[expose] public section

/-!
# A finite report from an average bound
-/

namespace Diameter.Average

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price

variable {Y F : Type} {n h f W M : Nat} {A : Layout (Fin n) Y} {face : Y → F}
    {w : Y → Int} {H : Graph (Fin n)} {a : Array Int}
    (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y)
    (b : enough n) (small : W^wider ≤ n) (sparse : h ≤ 6*n)

def report (w : Y → Int) (a : Array Int) :=
  let v := origin A S.vertices S.darts (A.vertex d) w (Slots.atKey S.vertices a) (width n)
  (result (Index.fin n) v.out (fixed S ok d b small sparse w v.out)).add (v.work+4)

def run (lo : ∀ i, -(M : Int) ≤ w i) (hi : ∀ i, w i ≤ (M : Int)) :=
  (obtainPrice S ok d lo hi (allowed b small sparse)).next (report S ok d b small sparse w)

include b in
theorem combine_report (x : Fin n) {δ : Fin n → Fin n → Int}
    (metric : Realizes H δ) (v : Meter (Fin n → Int)) (q : Meter (Fin n → Int))
    (p : Profile (fun x y => δ x y+v.out y-v.out x) v.out q.out)
    (c : Power (base n) v.work (E+500))
    (t : Power (base n) q.work (Divide.expansionBudget n W+100)) :
    let z := (result (Index.fin n) v.out q).add (v.work+4)
    IsReport H z.out.1 z.out.2 ∧ Power (base n) z.work (Divide.expansionBudget n W+200) := by
  refine ⟨result_spec x (a:=q) ?_ p,?_⟩
  · intro i j
    have e : δ i j+v.out j-v.out i+v.out i-v.out j = δ i j := by omega
    exact Eq.mpr (congrArg (Shortest H i j) e) (metric i j)
  have := upper b
  have g := (capacious b).toBase
  power_setup g
  apply Power.down _ (Nat.add_le_add_left (result_cost (Index.fin n) v.out q x) (v.work+4))
  unfold Divide.expansionBudget at *
  scale_cases (base n) W <;> closed_cost

variable (e : Reduction A w H (universal n) n) (avg : average A S.darts H n W)

include e avg

theorem report_spec (valid : FeasibleData A S.vertices w a) :
    let u := report S ok d b small sparse w a
    IsReport H u.out.1 u.out.2 ∧ Power (base n) u.work (Divide.expansionBudget n W+200) := by
  have env := allowed b small sparse
  have cap : n+h < 2^(width n) := by
    apply env.space.fits (i:=2*E) _ (by decide)
    have := env.upper
    have := env.darts
    power_setup env.space.toBase
    closed_cost
  let v := origin A S.vertices S.darts (A.vertex d) w (Slots.atKey S.vertices a) (width n)
  have r := origin_spec S.vertices S.darts (A.vertex d) _ valid e.real e.sub e.full cap
  obtain ⟨δ,m,pr⟩ := avg
  let q := fixed S ok d b small sparse w v.out
  have y := fixed_spec S ok d b small sparse m r.1 e pr
  have vc : Power (base n) v.work (E+500) := by
    have := env.upper
    have := env.darts
    power_setup env.space.toBase
    apply Power.down _ r.2
    unfold Seeded.cost Seeded.fee
    closed_cost
  exact combine_report b (A.vertex d) m v q y.1 vc y.2

theorem run_spec (lo : ∀ i, -(M : Int) ≤ w i) (hi : ∀ i, w i ≤ (M : Int)) :
    let u := run S ok d b small sparse lo hi
    IsReport H u.out.1 u.out.2 ∧ Power (base n) u.work (Divide.expansionBudget n W+300) := by
  let env := allowed b small sparse
  let x := obtainPrice S ok d lo hi env
  have h := original_spec S ok d lo hi env (original_safe e)
  have u := report_spec S ok d b small sparse e avg h.1
  let z := report S ok d b small sparse w x.out
  refine ⟨u.1,?_⟩
  have p : Power (base n) x.work (request 32+50) := h.2
  have t : Power (base n) z.work (Divide.expansionBudget n W+200) := u.2
  change Power (base n) (x.work+1+z.work) _
  power_setup env.space.toBase
  unfold Divide.expansionBudget at *
  scale_cases (base n) W <;> closed_cost

end Diameter.Average
