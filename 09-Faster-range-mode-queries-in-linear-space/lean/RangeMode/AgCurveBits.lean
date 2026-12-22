module

public import RangeMode.AgContourBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Contour Probe

variable {I : Type} {e : Env I} {a : I → Band.Params} {g b j r : I → Nat} {f : I → Tape}

theorem Curve.powerAt (p : Curve e a g f) (hb : Know e b) (hi : ∀ i, b i<g i) :
    Eval e (fun i => 2^(width (f i) (a i).t (b i))) (fun i => (a i).L) := by
  apply (p.widthAt hb hi).letVal
  intro l hh hw
  exact ((p.pull hh).pow hw (fun i => by
    have := p.widthLimit i (b i); have := large (a i); simp only [id] at * <;> omega)).eval _

theorem Curve.unary (p : Curve e a g f) (hb : Know e b) (hi : ∀ i, b i<g i) :
    Eval e (fun i => Contour.unary (f i) (a i).t (b i)) (fun i => (a i).Z^3) := by
  apply ((p.powerAt hb hi).mono (s:=fun i => (a i).Z^3)
    (fun i => Nat.le_trans (Nat.le_succ _) (Nat.le_trans (depth_cost _)
      ((a i).power (by decide))))).letVal
  intro l hh hw
  have pp := p.pull hh
  have hs : Access l (fun i => (a i).t+1)
      (fun i => Contour.hi (f i) (a i).t (b i)) (fun _ => 0) := by
    constructor
    intro J g' h x hf hx hl
    exact ((pp.pull hf).relative (hb.pull (hh.trans hf)) (fun _ => hi _) hx
      (fun i => by
        have := Nat.le_trans (a (h i)).tiny (ZN _); have := hl i; simp only [id] at * <;> omega)).div (hw.pull hf)
  have hx := pp.logWord (x:=fun i => 2*(a i).t) (fun _ => twice_t _)
  apply (unary_chunk pp.room pp.t pp.dub _ _ hx hs
    (fun i => hi_row (p.row i) (a i).tp _)).mono (fun i => bitCost (a i))
  · exact pp.nat (fun i => Nat.le_trans (Nat.succ_le_succ (twice_t (a i)))
      (Nat.le_trans (depth_cost _) (powerN _ (by decide))))
  exact pp.nat (fun _ => Nat.pow_le_pow_right (by decide) (twice_t _))

theorem digitBudget {w d : Nat} : d*(w/d+1)≤w+d := by
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm d (w/d)]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

theorem Curve.low (p : Curve e a g f) (hb : Know e b) (hi : ∀ i, b i<g i)
    (hr : Know e r) (hl : ∀ i, r i<width (f i) (a i).t (b i)) :
    Eval e (fun i => lowWord (f i) (a i).t (b i) (r i)) (fun i => (a i).Z^2) := by
  let d i := width (f i) (a i).t (b i)
  have hd i : d i≤(a i).L+1 := p.widthLimit i (b i)
  apply ((p.widthAt hb hi).mono (s:=fun i => (a i).Z^2)
    (fun _ => Nat.le_trans (Nat.le_succ _) (depth_cost _))).letVal
  intro l hh hw
  have pp := p.pull hh
  have hp := pp.pow hw (fun i => by have := hd i; have := large (a i); unfold d at *; simp only [id] at * <;> omega)
  have ht i : (a i).t/d i+1≤(a i).Z^2 := Nat.le_trans (Nat.succ_le_succ (Nat.le_trans
    (Nat.div_le_self ..) (by have := twice_t (a i); omega))) (depth_cost _)
  have hn := (pp.t.div hw).add pp.room.one (pp.nat (fun i =>
    Nat.le_trans (ht i) (powerN _ (by decide))))
  have hu : Access l (fun i => (a i).t/d i+1)
      (fun i x => lo (f i) (a i).t (b i) (x*d i+r i)) (fun _ => 0) := by
    constructor
    intro J l' h x hf hx hk
    have hs i := Nat.le_trans (Nat.mul_le_mul_right (d (h i)) (Nat.le_of_lt_succ (hk i)))
      (Nat.div_mul_le_self ..)
    have hm i := Nat.le_trans (a (h i)).tiny (ZN _)
    have ha := hx.mul (hw.pull hf) ((pp.pull hf).nat (fun i => Nat.le_trans (hs i) (hm i)))
    have he i : x i*d (h i)+r (h i)≤3*(a (h i)).N := by
      have := Nat.le_trans (hd (h i)) (Nat.le_trans (depth_cost _) (powerN _ (by decide)))
      have := hs i; have := hm i; have : r (h i)<d (h i) := hl (h i); omega
    have hv := ha.add (hr.pull (hh.trans hf)) ((pp.pull hf).broad
      (fun i => Nat.le_trans (he i) (Nat.mul_le_mul_right _ (by decide))))
    exact ((pp.pull hf).relative (hb.pull (hh.trans hf)) (fun _ => hi _) hv he).mod (hp.pull hf)
  apply (hu.pack pp.room hn hp (fun _ _ _ => Nat.mod_lt _ (Nat.pow_pos (by decide))) _).mono
  · intro i; simp only [steps,Nat.zero_add,Nat.mul_one]; exact ht i
  apply pp.word
  intro i
  change (2^d i)^((a i).t/d i+1)<lim (a i)
  rw [← Nat.pow_mul]
  apply within
  have := hd i; have := twice_t (a i); have := large (a i)
  exact Nat.le_trans digitBudget (by omega)

end RangeMode.AG
