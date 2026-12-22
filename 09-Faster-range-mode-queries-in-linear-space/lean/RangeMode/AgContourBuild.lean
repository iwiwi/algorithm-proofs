module

public import RangeMode.AgPathSource
public import RangeMode.AgSelectBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Contour Probe

variable {I J : Type} {e : Env I} {l : Env J} {h : J → I}
  {a : I → Band.Params} {g b j : I → Nat} {f : I → Tape}

structure Curve (e : Env I) (a : I → Band.Params) (g : I → Nat) (f : I → Tape) : Prop
    extends Scalars e a where
  count : Know e g
  pos : ∀ i, 0<g i
  cover : ∀ i, g i*(a i).t≤(a i).N
  row : ∀ i, Row (g i*(a i).t) (f i)
  source : Instant e f

theorem Curve.pull (p : Curve e a g f) (hh : Refines e l h) :
    Curve l (fun i => a (h i)) (fun i => g (h i)) (fun i => f (h i)) :=
  ⟨p.toScalars.pull hh,p.count.pull hh,fun _ => p.pos _,fun _ => p.cover _,
    fun _ => p.row _,p.source.pull hh⟩

theorem Curve.gN (p : Curve e a g f) (i : I) : g i≤(a i).N :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ (a i).tp) (p.cover i)

theorem Curve.base (p : Curve e a g f) (hb : Know e b) (hi : ∀ i, b i≤g i) :
    Know e (fun i => b i*(a i).t) :=
  hb.mul p.t (p.nat (fun i => Nat.le_trans (Nat.mul_le_mul_right _ (hi i)) (p.cover i)))

theorem Curve.atBase (p : Curve e a g f) (hb : Know e b) (hi : ∀ i, b i≤g i) :
    Know e (fun i => f i (b i*(a i).t)) :=
  p.source.atKey (p.base hb hi)

theorem Curve.widthLimit (p : Curve e a g f) (i : I) (b : Nat) :
    width (f i) (a i).t b≤(a i).L+1 :=
  width_bound (p.row i) (p.cover i) _ _

theorem Curve.widthAt (p : Curve e a g f) (hb : Know e b) (hi : ∀ i, b i<g i) :
    Eval e (fun i => width (f i) (a i).t (b i)) (fun i => (a i).L) := by
  have hk := hb.add p.room.one (p.nat (fun i => Nat.le_trans (hi i) (p.gN i)))
  have hv := (p.atBase hk hi).sub (p.atBase hb (fun i => Nat.le_of_lt (hi i)))
  have hx := (hv.div p.t).logSteps p.room p.L (p.logWord (fun _ => Nat.le_refl _))
    (fun i => Nat.le_of_succ_le_succ (p.widthLimit i (b i)))
  exact hx.add (p.room.one.eval _) (p.nat (fun i => Nat.le_trans (p.widthLimit i (b i))
    (Nat.le_trans (depth_cost _) (powerN _ (by decide)))))

theorem Curve.relative (p : Curve e a g f) (hb : Know e b) (hi : ∀ i, b i<g i)
    (hj : Know e j) (hl : ∀ i, j i≤3*(a i).N) :
    Know e (fun i => rel (f i) (a i).t (b i) (j i)) := by
  have hm i := Nat.le_of_lt (hi i)
  have hs := (p.base hb hm).add hj (p.broad (fun i => by
    have := Nat.le_trans (Nat.mul_le_mul_right _ (hm i)) (p.cover i)
    have := hl i; omega))
  exact (p.source.atKey hs).sub (p.atBase hb hm)

theorem Curve.offsetBound (p : Curve e a g f) (i : I) :
    offset (f i) (a i).t (g i)≤2*g i :=
  budget (p.row i) (a i).tp rfl

theorem Curve.offsets (p : Curve e a g f) :
    Writes e (fun i => g i+1) (fun i j => (offset (f i) (a i).t j : Int))
      (fun i => rounds (g i+1) (a i).L (a i).L) (fun i => 2*(g i+1)+1) := by
  apply Writes.sums (v:=fun i => width (f i) (a i).t) p.count p.L p.room
    ⟨fun hh hb hi => (p.pull hh).widthAt hb hi⟩ p.gN
  · exact p.broad (fun i => by have := p.gN i; have := NN (a i); omega)
  · exact p.nat (fun _ => Nat.le_refl _)
  exact p.broad (fun i => Nat.le_trans (p.offsetBound i) (by have := p.gN i; omega))

end RangeMode.AG
