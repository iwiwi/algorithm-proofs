module

public import Convolution.Digits.Merge

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Loop over decreasing depths, ending with an indexed array of
length one. The root is read from that array, including at depth zero. -/

namespace MSSC.Heavy.DigitTree

variable {A I : Type} [Model A] {zeta n t : I → Nat} {x : I → A}
    {q : I → Digit} {r : I → Rows}

def ascend (h : DigitTree n x q t zeta) (hr : ∀ i, Full (q i).n (r i))
    (g : Fast n x (fun i => (q i).values (r i) (t i))) :
    Work n x (fun i => (q i).values (r i) 0) (traffic q) := by
  let f i j := (q i).values (r i) (t i-j)
  have u : Work n x (fun i => f i (t i)) (traffic q) := by
    refine Work.iterate f h.height.fast h.height.poly ?_ ?_
    · exact g.work _
    · let X (p : Tick t) := (x p.1,p.2.val,f p.1 p.2.val)
      let j (p : Tick t) := t p.1-(p.2.val+1)
      let y (p : Tick t) := (p.2.val,f p.1 p.2.val)
      let N (p : Tick t) := n p.1
      have z := (Fast.id (n:=N) X).snd
      have a := (h.pull (fun p : Tick t => p.1)).attach y
      have i : Param N X (fun p => p.2.val) := ⟨z.fst,h.height.poly.tick⟩
      have v : Param N X j := a.height.sub (i.add (.const _ 1))
      refine a.merge v (fun p => by unfold j; have := p.2.isLt; omega) (r:=fun p => r p.1)
        (fun _ => hr _) (z.snd.change ?_)
      intro p
      have := p.2.isLt
      change f p.1 p.2.val = _
      unfold f
      rw [show t p.1-p.2.val=j p+1 by unfold j; omega]
  exact u.change fun _ => by simp [f]

def root (h : DigitTree n x q t zeta) (hr : ∀ i, Full (q i).n (r i))
    (g : Fast n x (fun i => (q i).values (r i) (t i))) :
    Work n x (fun i => (q i).best (r i)) (traffic q) :=
  (h.ascend hr g).finish
    (readLine (m:=fun _ => 2^0) (f:=fun i => (q i).answer (r i) 0)
      (Fast.id _) (Fast.zeroTable _) (.nat _ 0) (fun _ => by decide))

end MSSC.Heavy.DigitTree
