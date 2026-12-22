module

public import RangeMode.AgCurveLookup

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Contour

def curveTime (a : Band.Params) (g : Nat) := g*a.Z^4

theorem curveBudget (a : Band.Params) {g : Nat} (h : 0<g) :
    rounds (g+1) a.L a.L ≤ curveTime a g ∧ rowWords g≤curveTime a g ∧
    steps (2*g) (a.Z^3)≤curveTime a g := by
  have ht := factorZ (k:=3) a (n:=a.Z^3) (Nat.le_refl _)
  have hL : a.L≤a.Z^3 := Nat.le_trans (Nat.le_succ _)
    (Nat.le_trans (depth_cost _) (a.power (by decide)))
  have hp := Nat.pow_pos (n:=3) a.zp
  have hs := Nat.le_mul_of_pos_left a.L h
  change 8*a.Z^3+1≤a.Z^4 at ht
  have hm := Nat.mul_le_mul_left g ht
  have hh := Nat.mul_le_mul_left g hL
  have hu := Nat.le_mul_of_pos_right g hp
  simp only [rounds,steps,curveTime,rowWords,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul,
    Nat.mul_left_comm g 8,Nat.mul_assoc 2] at *
  omega

variable {I : Type} {e : Env I} {a : I → Band.Params} {g s : I → Nat} {f : I → Tape}

theorem Curve.column {v : I → Tape} {n t : I → Nat} (p : Curve e a g f)
    (hn : Know e n) (hv : Access e n v t)
    (hi : ∀ i, n i≤2*g i) (ht : ∀ i, t i≤(a i).Z^3) :
    Writes e n (fun i j => (v i j : Int)) (fun i => curveTime (a i) (g i)) s :=
  (Writes.nat hn hv).mono (fun i => Nat.le_trans (steps_le (hi i) (ht i))
    (curveBudget (a i) (p.pos i)).2.2)

theorem Curve.columns (p : Curve e a g f)
    (hc : Cached e (fun i => g i+1) (fun i k => (offset (f i) (a i).t k : Int))) :
    Writes e (fun i => rowWords (g i)) (fun i => rowMem (g i) (a i).t (f i))
      (fun i => curveTime (a i) (g i)) s := by
  have hi i : g i≤2*g i := by omega
  have ht i : (a i).L≤(a i).Z^3 := Nat.le_trans (Nat.le_succ _)
    (Nat.le_trans (depth_cost _) ((a i).power (by decide)))
  have hr i : 0≤(a i).Z^3 := Nat.zero_le _
  have ha := p.column (t:=fun _ => 0) (s:=s) (v:=fun i b => f i (b*(a i).t)) p.count
    ⟨fun hf hb hl => (p.pull hf).atBase hb (fun i => Nat.le_of_lt (hl i))⟩ hi hr
  have hb := p.column (s:=s) (v:=fun i => width (f i) (a i).t) p.count
    ⟨fun hf hb hl => (p.pull hf).widthAt hb hl⟩ hi ht
  have hd := p.column (s:=s) (v:=fun i => Contour.unary (f i) (a i).t) p.count
    ⟨fun hf hb hl => (p.pull hf).unary hb hl⟩ hi (fun _ => Nat.le_refl _)
  have he := p.column (t:=fun _ => 0) (s:=s) (v:=fun i => offset (f i) (a i).t) p.count
    ⟨fun hf hb hl => (hc.pull hf).at hb (fun i => Nat.lt_succ_of_lt (hl i))⟩ hi hr
  have hg := p.room.two.mul p.count (p.broad (fun i => by have := p.gN i; omega))
  have hu := p.column (s:=s) (v:=fun i => payloadEntry (f i) (a i).t (g i))
    (t:=fun i => (a i).Z^2) hg
    ⟨fun hf hj hl => (p.pull hf).entry (hc.pull hf) hj hl⟩
    (fun _ => Nat.le_refl _) (fun i => (a i).power (by decide))
  exact ha.join (hb.join (hd.join (he.join (hu.congr (fun _ _ _ => payload_eq ..)))))

theorem Curve.write (p : Curve e a g f) :
    Writes e (fun i => rowWords (g i)) (fun i => rowMem (g i) (a i).t (f i))
      (fun i => curveTime (a i) (g i)) (fun i => 4*(g i+1)+1) := by
  have h i := curveBudget (a i) (p.pos i)
  apply (p.offsets.mono (u:=fun i => curveTime (a i) (g i))
    (fun i => (h i).1)).usingTable (b:=fun _ => 0)
  · intro i; omega
  · intro i; omega
  · intro i; have := p.pos i; have ha := (h i).2.1; unfold rowWords at ha; omega
  · exact fun i => (h i).2.1
  exact fun hf hc => (p.pull hf).columns hc

end RangeMode.AG
