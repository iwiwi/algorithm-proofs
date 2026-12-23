module

public import Convolution.Chunks.Next

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Schedules for any fixed number of levels. The run with three levels
is used below. Each loop performs exactly m iterations, even if only a
partial last block remains. -/

namespace MSSC.Chunks
open Wide

abbrev spanAt {I : Type} (m : I → Nat) (q : Nat) := fun z => m z ^ q

abbrev afterBlock {I : Type} (p : I → Input) (i m : I → Nat) (q : Nat) :=
  fun z => (p z).state (min (i z + m z ^ q) ((p z).b+1))

def Block (q : Nat) :=
  ∀ {I A : Type} [Model A] {n i w m : I → Nat} {x : I → A} {p : I → Input} {r : I → Data},
    Window n x p i w r → Known n x m → (∀ z, 0 < m z) →
    Within n (spanAt m q) (width p) → Fast n x (fun z => (p z).state (i z)) →
    Act n (speed p) x (afterBlock p i m q) (bill p (spanAt m (q+1)))

def Inner (q : Nat) :=
  ∀ {I A : Type} [Model A] {n i j w m : I → Nat} {x : I → A} {p : I → Input} {r : I → Data},
    Window n x p i w r → Known n x m → (∀ z, 0 < m z) →
    Within n (spanAt m (q+1)) (width p) → Known n x j →
    (∀ z, i z ≤ j z) → (∀ z, j z ≤ (p z).b+1) →
    (∀ z, j z-i z + m z^q ≤ m z^(q+1)) →
    Fast n x (fun z => (p z).state (j z)) →
    Act n (speed p) x (afterBlock p j m q) (bill p (spanAt m (q+1)))

def single : Inner 0 := by
  intro I A _ n i j w m x p r h hm hp hw hj ha he len hh
  exact h.advance hj ha he hh
    (shrink h.base.shelf (hm.small.pow (.const 1)) (fun z => Nat.pow_pos (hp z)) hw)
    (fun z => len z)

def nest {q : Nat} (child : Block q) : Inner q := by
  intro I A _ n i j w m x p r h hm hp hw hj ha he len hh
  have g := shrink h.base.shelf (hm.small.pow (.const (q+1))) (fun z => Nat.pow_pos (hp z)) hw
  have a := h.restart hj ha he hh g hw (fun z => Nat.le_trans (Nat.le_add_right ..) (len z))
  have hv : Within n (spanAt m q) (width p) :=
    hw.mono fun z => Nat.pow_le_pow_right (hp z) (Nat.le_succ q)
  exact a.work.save (child a.win (hm.attach _) hp hv (hh.attach _))

theorem boundary {i r t b : Nat} :
    min (min (i+r*t) b + r) b = min (i+r*(t+1)) b := by
  rw [Nat.mul_succ]; omega

theorem interval {i t m b q : Nat} (h : t < m) :
    min (i+m^q*t) b - i + m^q ≤ m^(q+1) := by
  have := Nat.mul_le_mul_left (m^q) h
  rw [Nat.mul_succ] at this
  rw [Nat.pow_succ]
  omega

def layer (q : Nat) (next : Inner q) : Block (q+1) := by
  intro I A _ n i w m x p r h hm hp hw hh
  let j z l := min (i z + m z^q*l) ((p z).b+1)
  let s z l := (p z).state (j z l)
  let b := bill p (spanAt m (q+1))
  let c := bill p (spanAt m (q+1+1))
  have count : Within n m c := .by_le fun z =>
    Nat.le_trans (Nat.le_self_pow (Nat.succ_ne_zero (q+1)) _)
      (Nat.le_mul_of_pos_right _ (peak_positive _))
  have fee : Within n (fun z => m z * b z) c := .by_le fun z => by
    unfold b c bill spanAt
    rw [Nat.pow_succ _ (q+1),Nat.mul_comm _ (m z),Nat.mul_assoc]
    exact Nat.le_refl _
  have v : Act n (speed p) x (fun z => s z (m z)) c := by
    apply roundsAct (k:=b) s (hm.fast.act _ _) hm.small _ _ count fee
    · exact (hh.act _ _).change (fun z => by simp [s,j,Nat.min_eq_left (h.start z)])
    · let X (z : Tick m) := (x z.1,z.2.val,s z.1 z.2.val)
      let N (z : Tick m) := n z.1
      have a := (h.pull (Sigma.fst (β:=fun z => Fin (m z)))).attach
        (fun z => (z.2.val,s z.1 z.2.val))
      have ht : Small N (fun z => z.2.val) :=
        (hm.small.reindex Sigma.fst).le fun z => Nat.le_of_lt z.2.isLt
      have e := Fast.id (n:=N) X
      have u := hm.tick m s
      have y := u.pow (Known.nat _ q).fast (.const q)
      have hj : Known N X (fun z => j z.1 z.2.val) :=
        (a.index.add (y.mul (e.snd.fst.see ht))).min a.base.num
      apply (next a u (fun _ => hp _) (hw.reindex Sigma.fst) hj
        (fun z => Nat.le_min.mpr ⟨Nat.le_add_right ..,h.start z.1⟩)
        (fun _ => Nat.min_le_right ..) (fun z => interval z.2.isLt) e.snd.snd).change
      intro z
      unfold afterBlock s j
      rw [boundary]
  exact v.change fun z => by simp only [afterBlock,s,j,Nat.pow_succ]

def levels : (q : Nat) → Block (q+1)
  | 0 => layer 0 single
  | q+1 => layer (q+1) (nest (levels q))

end MSSC.Chunks
