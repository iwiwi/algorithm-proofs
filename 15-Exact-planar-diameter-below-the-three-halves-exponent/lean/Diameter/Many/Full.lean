module

public import Diameter.Many.Tables
public import Diameter.Hub.Full

@[expose] public section

/-!
# A report in the actual graph using one pricing pass per network
-/

namespace Diameter.Many

open Planar.QCircuit Planar.Credit Meter

open Analysis Multiple Signed Price Average

variable {Y F : Type} {n h f W M : Nat} {A : Layout (Fin n) Y} {face : Y → F}
    {G H : Graph (Fin n)} {w c : Y → Int} {p : Fin n → Int}
    (S : A.Sphere face n h f) (ok : A.Loopless) (d : Y)
    (z : enough n) (small : W^wider ≤ n) (sparse : h ≤ 6*n)
    (os : List (Fin n))

def report (c : Y → Int) (p : Fin n → Int) (ws : List Layer) :=
  let u := Average.recover S ok d z sparse W small c p
  let v := rows S ok d z small sparse p (data S.darts u.out) ws
  (result (Index.fin n) (fun _ => 0) v).add (u.work+12)

def join (w c : Y → Int) (x y : Array Int) :=
  let t := tables S w (Slots.atKey S.vertices x) os
  let v := Hub.toward S (A.vertex d) c (Slots.atKey S.vertices y)
  (report S ok d z small sparse c v.out t.out).add (t.work+v.work+11)

variable (lo : ∀ i, -(M : Int) ≤ w i) (hi : ∀ i, w i ≤ (M : Int))
    (lc : ∀ i, -(M : Int) ≤ c i) (hc : ∀ i, c i ≤ (M : Int))

def bindPrices (w c : Y → Int) (t v : Meter (Array Int)) :=
  (join S ok d z small sparse os w c t.out v.out).add (t.work+v.work+11)

def run :=
  let t := obtainPrice S ok d lo hi (allowed z small sparse)
  let v := obtainPrice S ok d lc hc (allowed z small sparse)
  bindPrices S ok d z small sparse os w c t v

variable (s : Spokes G H os) (e : Reduction A w G (universal n) n)
    (f₀ : Reduction A c H (universal n) n) (avg : average A S.darts H n W)
    (count : smallSet n os.length)
include s e f₀ avg count

theorem report_spec (core : ∀ x, Shortest H x (A.vertex d) (p x))
    {l : Fin n → Layer} (a : ∀ o, Distances S.vertices G o (l o)) :
    let y := report S ok d z small sparse c p (os.map l)
    IsReport G y.out.1 y.out.2 ∧ Power (base n) y.work (Divide.expansionBudget n W+25900) := by
  obtain ⟨Z,r,lat⟩ := avg
  let u := Average.recover S ok d z sparse W small c p
  let v := rows S ok d z small sparse p (data S.darts u.out) (os.map l)
  have q := recover_spec S ok d z small sparse r core f₀
  have ready := Hub.prepare S r core f₀ lat q.1 q.2.1
  have h : smallSet n (os.map l).length := by rwa [List.length_map]
  have j := rows_spec S ok d z small sparse (fun x => Hub.lengthBound S.vertices f₀ (core x))
    (fun x y => Hub.lengthBound S.vertices f₀ (r x y)) ready (legal S e l a) h
  refine ⟨?_,?_⟩
  · have g : Profile (Many.lower S.vertices Z (os.map l)) (fun _ => 0) v.out := by
      intro x t
      simpa only [Int.sub_zero] using j.1 x t
    refine result_spec (A.vertex d) (a:=v) ?_ g
    simpa only [Int.add_zero,Int.sub_zero] using cut s r a
  have iu : Power (base n) u.work (lastBudget+150) := q.2.2
  have iv : Power (base n) v.work (Divide.expansionBudget n W+25860) := j.2
  have := upper z
  have g := (capacious z).toBase
  power_setup g
  apply Power.down _ (Nat.add_le_add_left
    (result_cost (Index.fin n) (fun _ => 0) v (A.vertex d)) (u.work+12))
  unfold Divide.expansionBudget at *
  scale_cases (base n) W <;> closed_cost

theorem join_spec {x y : Array Int}
    (p : FeasibleData A S.vertices w x) (q : FeasibleData A S.vertices c y) :
    let y := join S ok d z small sparse os w c x y
    IsReport G y.out.1 y.out.2 ∧ Power (base n) y.work (Divide.expansionBudget n W+26000) := by
  let t := tables S w (Slots.atKey S.vertices x) os
  let v := Hub.toward S (A.vertex d) c (Slots.atKey S.vertices y)
  let k := report S ok d z small sparse c v.out t.out
  have i := tables_cost S z sparse e p count
  have j := Hub.toward_spec S z sparse (A.vertex d) q f₀.real f₀.sub f₀.full
  have m : IsReport G k.out.1 k.out.2 ∧ Power (base n) k.work (Divide.expansionBudget n W+25900) := by
    unfold k t
    rw [contents]
    exact report_spec (p:=v.out) S ok d z small sparse os s e f₀ avg count j.1
      (fun o => (one_spec S z sparse e p o).1)
  exact Hub.attach (x:=t.work) (y:=v.work) (v:=k) z i j.2 m (by unfold Divide.expansionBudget; scale_cases (base n) W <;> decide)

theorem bindPrices_spec (t v : Meter (Array Int))
    (i : FeasibleData A S.vertices w t.out ∧ Power (base n) t.work (Price.request 32+50))
    (j : FeasibleData A S.vertices c v.out ∧ Power (base n) v.work (Price.request 32+50)) :
    let y := bindPrices S ok d z small sparse os w c t v
    IsReport G y.out.1 y.out.2 ∧ Power (base n) y.work (Divide.expansionBudget n W+26100) := by
  let k := join S ok d z small sparse os w c t.out v.out
  have m := join_spec (x:=t.out) (y:=v.out) S ok d z small sparse os s e f₀ avg count i.1 j.1
  exact Hub.attach (x:=t.work) (y:=v.work) (v:=k) z i.2 j.2 m (by unfold Divide.expansionBudget; scale_cases (base n) W <;> decide)

theorem run_spec :
    let y := run S ok d z small sparse os lo hi lc hc
    IsReport G y.out.1 y.out.2 ∧ Power (base n) y.work (Divide.expansionBudget n W+26100) :=
  bindPrices_spec S ok d z small sparse os s e f₀ avg count
    (obtainPrice S ok d lo hi (allowed z small sparse))
    (obtainPrice S ok d lc hc (allowed z small sparse))
    (original_spec S ok d lo hi (allowed z small sparse) (original_safe e))
    (original_spec S ok d lc hc (allowed z small sparse) (original_safe f₀))

end Diameter.Many
