module

public import RangeMode.AgUnaryCode

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Unary Probe Contour

theorem pop_succ (j x : Nat) : (pop (j+1) x).val=(pop j x).val+x/2^j%2 := by
  induction j generalizing x with
  | zero => simp [pop]
  | succ j ih =>
    change x%2 + (pop (j+1) (x/2)).val=x%2+(pop j (x/2)).val+x/2^(j+1)%2
    rw [ih,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm 2,Nat.add_assoc]

theorem pop_bound (j x : Nat) : (pop j x).val≤j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => rw [pop_succ]; omega

variable {I : Type} {e : Env I} {j n x s : I → Nat} {a : I → Band.Params}

theorem KnownPop (he : Room e) (hn : Know e n) (hw : Word e n) (hx : Know e x) :
    Eval e (fun i => (pop (n i) (x i)).val) n := by
  apply (sweep (a:=fun i k => (pop k (x i)).val) (t:=fun _ => 0) he hn (Know.zero _) _).mono
    (fun i => by simp [steps])
  intro J g f k hf hk hi hu
  apply (hu.add (((hx.pull hf).shr hk).mod (he.two.pull hf)) ((hw.pull hf).le ?_)).congr
  · intro i; exact (pop_succ ..).symm
  intro i; rw [←pop_succ]; exact Nat.le_trans (pop_bound ..) (hi i)

theorem twice_t (a : Band.Params) : 2*a.t≤a.L := by
  unfold Band.Params.L; have := a.ample; omega

theorem bitCost (a : Band.Params) : unaryCost (2*a.t)≤a.Z^3 := by
  have hh : 2*a.t≤a.Z^1 := by rw [Nat.pow_one]; exact Nat.le_trans (twice_t a) (LZ a)
  exact step_by a hh hh

theorem Scalars.dub (p : Scalars e a) : Know e (fun i => 2*(a i).t) :=
  p.room.two.mul p.t (p.nat (fun _ => Nat.le_trans (twice_t _) (Nat.le_trans (LZ _) (ZN _))))

theorem Scalars.selectValue (p : Scalars e a) (hx : Know e x) (hj : Know e j)
    (hi : ∀ i, j i<(a i).t) :
    Eval e (fun i => selectVal (a i).t (x i) (j i)) (fun i => unaryCost (2*(a i).t)) := by
  have hw := p.nat (x:=fun i => 2*(a i).t)
    (fun _ => Nat.le_trans (twice_t _) (Nat.le_trans (LZ _) (ZN _)))
  have hp : Access e (fun i => 2*(a i).t) (fun i k => bit (decide ((pop k (x i)).val≤j i)))
      (fun i => 2*(a i).t) := by
    constructor
    intro J g f k hf hk hl
    have hu := KnownPop (p.room.pull hf) hk ((hw.pull hf).le
      (fun i => Nat.le_of_lt (hl i))) (hx.pull hf)
    apply (hu.mono (fun i => Nat.le_of_lt (hl i))).letVal
    intro l hl' ha
    exact Know.eval (Flag.le (p.room.pull (hf.trans hl')) ha
      (hj.pull (hf.trans hl'))) _
  have hb := hj.add p.room.one (hw.le (fun i => by have := hi i; omega))
  apply (hp.sum p.room p.dub _).sub (hb.eval _)
  apply hw.le
  intro i
  exact Nat.le_trans (total_bound (a:=1) (fun _ _ => bit_le _)) (Nat.le_of_eq (Nat.mul_one _))

theorem select_cost (a : Band.Params) :
    steps (2^(2*a.t)) (steps a.t (unaryCost (2*a.t)))≤a.N := by
  have h1 : 2^(2*a.t)≤a.Z^2 := by rw [Band.Params.Z,←Nat.pow_mul,Nat.mul_comm]; exact Nat.le_refl _
  have h2 : a.t≤a.Z^1 := by rw [Nat.pow_one]; exact a.tiny
  exact Nat.le_trans (step_by a h1 (step_by a h2 (bitCost a))) (powerN a (by decide))

theorem Scalars.selectTable (p : Scalars e a) (s : I → Nat) :
    Writes e (fun i => selWords (a i).t) (fun i => selTable (a i).t) (fun i => (a i).N) s := by
  have ht := p.pow p.dub (fun i => by have := twice_t (a i); omega)
  apply (Writes.grid (v:=fun i x j => (selectVal (a i).t x j : Int))
    (m:=fun i => (a i).t) (t:=fun i => steps (a i).t (unaryCost (2*(a i).t))) ht _).mono
    (fun i => select_cost (a i))
  intro J g f x hf hx _
  exact Writes.nat (p.t.pull hf) ⟨fun hh hj hi => (p.pull (hf.trans hh)).selectValue
    (hx.pull hh) hj hi⟩

end RangeMode.AG
