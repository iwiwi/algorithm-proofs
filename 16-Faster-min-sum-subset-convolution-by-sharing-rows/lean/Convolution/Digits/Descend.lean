module

public import Convolution.Digits.Tree

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Generate the data for all leaves of the balanced digit tree.
Each level is reindexed by the positions of its children. -/

namespace MSSC.Heavy.DigitTree

variable {A I : Type} [Model A] {zeta n j t a : I → Nat} {x : I → A}
    {q : I → Digit}

def child (h : DigitTree n x q t zeta) (_hj : Param n x j) (lt : ∀ i, j i < t i)
    (g : Fast n x (fun i => (q i).nodes (j i)))
    (ha : Known n x a) (hi : ∀ i, a i < 2^(j i+1)) :
    Work n x (fun i => ((q i).node (j i+1) (a i)).data)
      (fun i => conversion (q i) (zeta i) (t i) (j i)) := by
  let d i := (q i).node (j i) (a i/2)
  have u : Fast n x (fun i => (d i).data) := by
    apply readLine (m:=fun i => 2^j i) (f:=fun i v => ((q i).node (j i) v).data)
      g (defaultNode _) (ha.div (.nat _ 2))
    intro i
    have := hi i
    rw [Nat.pow_succ] at this
    omega
  have v := (ha.mod (.nat _ 2) (fun _ => by decide)).eq (.nat _ 0)
  have hd : Poly n (dim d) := h.dimCode.poly.mono fun _ => Nat.le_of_eq (Digit.node_dim ..)
  have hw (i) : (d i).w = span (zeta i) (t i) (j i) :=
    Digit.node_width (h.size i) (Nat.le_of_lt (lt i)) _
  have hp (i) : 0 < (d i).w := (hw i).symm ▸ h.span_pos ..
  apply (divide (q:=d) u hd hp v).weaken
  intro i
  rw [hw,show (d i).n=(q i).n from Digit.node_dim ..]
  exact Nat.le_refl _

def descend (h : DigitTree n x q t zeta) (hj : Param n x j) (lt : ∀ i, j i < t i)
    (g : Fast n x (fun i => (q i).nodes (j i))) :
    Work n x (fun i => (q i).nodes (j i+1)) (traffic q) := by
  let r i := 2^(j i+1)
  let l i := List.range (r i)
  have hr : Known n x r := (hj.add (.const _ 1)).pow2
  have a := (h.member l).child (hj.member l) (fun _ => lt _) (g.member l)
    (indexCode hr) (fun z => List.mem_range.mp z.2.property)
  exact buildLine (f:=fun i v => ((q i).node (j i+1) v).data)
    hr (fun _ => h.conv_pos ..) (h.next_cost lt) a

def start (_h : DigitTree n x q t zeta) (hg : Fast n x (fun i => (q i).data)) :
    Work n x (fun i => (q i).nodes 0) (traffic q) := by
  let f i v := ((q i).node 0 v).data
  apply storeLine (m:=fun _ => 2^0) (f:=f) (.nat _ 1) ((Poly.const 1).within _)
  exact (hg.cons (.nil _ _)).work _

def leaves (h : DigitTree n x q t zeta) (hg : Fast n x (fun i => (q i).data)) :
    Work n x (fun i => (q i).nodes (t i)) (traffic q) := by
  let f i := (q i).nodes
  apply Work.iterate f h.height.fast h.height.poly (h.start hg)
  let X (p : Tick t) := (x p.1,p.2.val,f p.1 p.2.val)
  have g := (Fast.id (n:=fun p : Tick t => n p.1) X).snd
  have u := (h.pull (fun p : Tick t => p.1)).attach (fun p => (p.2.val,f p.1 p.2.val))
  exact u.descend ⟨g.fst,h.height.poly.tick⟩ (fun p => p.2.isLt) g.snd

end MSSC.Heavy.DigitTree
