module

public import Lift.Coordinates

/-! # The resource inequality from the test, including the case of a single layer -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

variable {R d j m M a b : Nat}

theorem cancel_q {x y z : QReal} (hz : 0<z) (h : z*x ≤ z*y) : x≤y := by
  apply Classical.byContradiction
  intro hn
  exact mul_strict (show y<x from hn) hz (by rw [times_comm x,times_comm y]; exact h)

theorem twice_nat (M : Nat) : ofRat ((2*M:Nat):Rat) = 2*ofRat M := by
  rw [Rat.natCast_mul,Rat.natCast_ofNat,embed_mul,embed_two]

noncomputable def reserve (R : Nat) (p δ : Rat) : QReal :=
  2*(HRat p - IRat p δ - ofRat δ*ln 2 + ofRat (eta R)) +
  ofRat (δ*(2-δ/(1-p)-δ/p)/64)

structure Budget (R : Nat) (p δ : Rat) (x y z : Point) : Prop where
  lo : y.small (p-δ)
  hi : z.small (p+δ)
  split : x.e = ofRat δ
  low : x.l = ofRat (piece (δ/(1-p))) * y.e
  high : x.r = ofRat (piece (δ/p)) * z.e
  cost : 2*IRat p δ + y.c + z.c ≤ 2*x.c
  pay : y.c+z.c+leftDebit (δ/(1-p)) y+rightDebit (δ/p) z ≤ reserve R p δ

theorem charge_floor (hM : 0<M) (s v : Stat) (a b : Nat) (h : Legal M (s.ones+v.ones) s.ones) :
    let p := fraction (s.ones+v.ones) (2*M)
    let δ := fraction (v.ones-s.ones) (2*M)
    let t := fee M s v+a+b
    ofRat ((2*M:Nat):Rat)*IRat p δ + ofRat M*((coords M s a).c+(coords M v b).c)
      ≤ ofRat t*ln 2 := by
  have hx := log_floor h hM
  rw [show s.ones+v.ones-2*s.ones=v.ones-s.ones by omega] at hx
  dsimp only [fee]
  rw [dist,charge_eq hM,charge_eq hM,Rat.natCast_add,Rat.natCast_add,ofRat_add,ofRat_add]
  grind

theorem reserve_scale (hM : 0<M) (p : Rat) (Z R : Nat) :
    let δ := fraction Z (2*M)
    ofRat M * reserve R p δ =
      ofRat ((2*M:Nat):Rat)*(HRat p+ofRat (eta R)) - ofRat Z*ln 2 +
      ofRat ((Z:Rat)*(2-δ/(1-p)-δ/p)/128) - ofRat ((2*M:Nat):Rat)*IRat p δ := by
  have hn : 0<2*M := by omega
  have he : ∀ x : Rat, ofRat M * ofRat (fraction Z (2*M)*x/64) = ofRat ((Z:Rat)*x/128) := by
    intro x
    rw [← embed_mul];congr 1
    have hh := frac_eq (a:=Z) hn
    rw [Rat.natCast_mul,Rat.natCast_ofNat] at hh
    grind
  have hx := frac_scale hn Z
  rw [twice_nat] at hx
  dsimp only [reserve]
  rw [dist,he,twice_nat,← hx]
  grind

theorem test_budget (hr : 512≤R) (he : m=bottom R) (hd : d+j+1≤32*R) (hj : j≤2)
    {p q : DataAt j} (ht : Test scalar (32*R) m d (.fork p q)
      (fee (width (d+j) m) (stat p) (stat q) + a + b)) :
    let s := stat p
    let v := stat q
    let M := width (d+j) m
    let t := fee M s v + a + b
    Budget R (fraction (s.ones+v.ones) (2*M)) (fraction (v.ones-s.ones) (2*M))
      (coords (2*M) (s.join v) t) (coords M s a) (coords M v b) := by
  have hf := test_ok ht
  have hm : 0<m := by rw [he,bottom]; exact Nat.pow_pos (by decide)
  let M := width (d+j) m
  let s := stat p
  let v := stat q
  let t := fee M s v+a+b
  have hM : 0<M := width_pos hm
  have hn : 0<2*M := by omega
  have h : Legal M (s.ones+v.ones) s.ones := by
    dsimp only [s,v];rw [ones_eq,ones_eq];exact hf.2.2
  have hl : load p=s.ones := (ones_eq p).symm
  have hh : load q=v.ones := (ones_eq q).symm
  obtain ⟨_,_,_,_,_,h₀,h₁⟩ := pop_bounds hM h
  have hu := coords_small hm hf.1 a
  have hw := coords_small hm hf.2.1 b
  rw [hl,h₀] at hu
  rw [hh,h₁] at hw
  have hcomp := component_fork hM s v t a b h
  have hc := charge_floor hM s v a b h
  dsimp only at hc
  have hm' := embed_pos (rat_natCast_pos hM)
  refine ⟨hu,hw,rfl,hcomp.1,hcomp.2,?_,?_⟩
  · rw [twice_nat] at hc
    have hs := charge_eq hn (s.join v) t
    rw [twice_nat] at hs
    apply cancel_q hm'
    rw [← hs] at hc
    grind
  · obtain ⟨hz,hy⟩ := zeds hM h
    have hb := test_log hr he hd hj ht
    dsimp only at hb
    rw [hl,hh,← hz,← hy] at hb
    apply cancel_q hm'
    rw [reserve_scale hM,dist,dist,(debit_eq hM _ _ _).1,(debit_eq hM _ _ _).2]
    grind

end VariableTree.Analysis
