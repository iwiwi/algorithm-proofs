module

public import Convolution.Chunks.Radix

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Executing the three levels and converting the final state into
the signed answers, with no term in the polynomial depending on b. -/

namespace MSSC.Chunks
open Wide

variable {A I : Type} [Model A] {n : I → Nat} {x : I → A} {p : I → Input}

def Base.states (h : Base n x p) :
    Act n (speed p) x (fun z => (p z).state ((p z).b+1)) (fun z => charge (p z)) := by
  let m z := arity (p z).b
  have hm : Known n x m := ((h.num.bitSize.div 3).add (.const _ 1)).pow2
  have hw : Within n (spanAt m 3) (width p) :=
    ((Within.refl n (width p)).factor (.const 32)).mono fun _ => above _
  have u := levels 2 h.emptyWindow hm (fun _ => arity_pos _) hw (Fast.zeroTable _)
  have hc : Within n (bill p (spanAt m 4)) (fun z => charge (p z)) := by
    apply ((Within.refl _ _).factor (.const 32)).mono
    intro z
    unfold bill spanAt charge m
    rw [Nat.mul_right_comm _ (peakRate _)]
    exact Nat.mul_le_mul_right _ (power_cost _)
  exact (u.budget hc).change fun z => by
    simp only [afterBlock,Nat.zero_add]
    rw [Nat.min_eq_right (below _)]

def Base.solve (h : Base n x p) :
    Act n (speed p) x (fun z => encode (p z).n (p z).solve) (fun z => charge (p z)) := by
  let s z := (p z).state ((p z).b+1)
  let X z := (x z,s z)
  let l z := cube (p z).n
  have g := h.attach s
  have u := g.state (i:=width p) (fun _ => Nat.le_refl _) (Fast.id _).snd
  have hw : Within n (fun z => (p z).b) (width p) := .by_le fun _ => Nat.le_succ _
  have a := (Long.lit _ 2).up g.bits hw
  have v := u.sub (a.member l)
  have w : Work n X (fun z => (p z).solve) (unitCost p) := g.fill v
  apply h.states.saveLocal
  apply Work.weaken _ (fun _ => one _)
  apply w.save
  exact ((g.dimension.attach _).write (Fast.id _).snd).weaken (fun _ => cube_peak _)

end MSSC.Chunks
