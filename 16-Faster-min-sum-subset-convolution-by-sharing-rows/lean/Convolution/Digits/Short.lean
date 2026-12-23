module

public import Convolution.Digits.Arity

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Invoke the general checkpoint schedule at J=j+1 levels. The
arity is computed by the program from its own precision header. -/

namespace MSSC.Heavy

open Chunks Wide

variable {A I : Type} [Model A] {n : I → Nat} {p : I → Input} {x : I → A}

def shortStates (j : Nat) (h : Base n x p) (e : ∀ i, (p i).b < 2^((p i).n/3)) :
    Act n (Chunks.speed p) x (fun i => (p i).state ((p i).b+1)) (fun i => allowance j (p i)) := by
  let m i := arity j (p i).b
  have hm : Known n x m := ((h.num.bitSize.div (j+1)).add (.const _ 1)).pow2
  have hw : Within n (spanAt m (j+1)) (Chunks.width p) :=
    ((Within.refl n (Chunks.width p)).factor (.const (extra j))).mono fun _ => arity_max ..
  have u := Chunks.levels j h.emptyWindow hm (fun _ => arity_pos ..) hw (Fast.zeroTable _)
  have hc : Within n (Chunks.bill p (spanAt m (j+1+1))) (fun i => allowance j (p i)) := by
    apply ((Within.refl _ _).factor (.const (extra j))).mono
    intro i
    unfold Chunks.bill spanAt allowance weight multiplier m
    rw [Nat.pow_succ _ (j+1),ite_eq_left (e i),Nat.mul_right_comm _ (peakRate _)]
    apply Nat.mul_le_mul_right
    exact Nat.le_trans (Nat.mul_le_mul_right _ (arity_max ..)) (Nat.le_of_eq (Nat.mul_right_comm ..))
  exact (u.budget hc).change fun _ => by
    simp only [afterBlock,Nat.zero_add]
    rw [Nat.min_eq_right (arity_min ..)]

def shortProgram (j : Nat) (h : Base n x p) (e : ∀ i, (p i).b < 2^((p i).n/3)) :
    Act n (Chunks.speed p) x (fun i => encode (p i).n (p i).solve)
      (fun i => allowance j (p i)) := by
  let s i := (p i).state ((p i).b+1)
  let X i := (x i,s i)
  let l i := cube (p i).n
  have g := h.attach s
  have u := g.state (i:=Chunks.width p) (fun _ => Nat.le_refl _) (Fast.id _).snd
  have hw : Within n (fun i => (p i).b) (Chunks.width p) := .by_le fun _ => Nat.le_succ _
  have v := u.sub (((Long.lit _ 2).up g.bits hw).member l)
  have w : Work n X (fun i => (p i).solve) (unitCost p) := g.fill v
  apply (shortStates j h e).saveLocal
  apply Work.weaken _ (fun _ => Nat.le_mul_of_pos_left _ (weight_pos ..))
  apply w.save
  exact ((g.dimension.attach _).write (Fast.id _).snd).weaken (fun _ => cube_peak _)

end MSSC.Heavy
