module

public import Convolution.Digits.Amortize

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! The state contains a stack and the current active rows. At the end
we retain only the stack of minimum tables for the upward pass. -/

namespace MSSC.Heavy

def Digit.state (q : Digit) (r : Rows) (t i : Nat) := (q.stack r t i,q.before r t i)

namespace Tree

variable {A I : Type} [Model A] {n t a : I → Nat} {x : I → A}
    {q : I → Digit} {r : I → Rows}

def visit (h : Tree n x q t)
    (g : Fast n x (fun i => (q i).nodes (t i)))
    (hr : ∀ i, Full (q i).n (r i)) (hv : ∀ i, volume (q i).n (r i) ≤ 3^(q i).n)
    (ha : Known n x a) (he : ∀ i, a i < 2^t i)
    (hs : Fast n x (fun i => (q i).state (r i) (t i) (a i))) :
    Act n (speed q) x (fun i => (q i).state (r i) (t i) (a i+1))
      (fun i => (q i).prices (r i) (t i) (a i)) := by
  let d i := (q i).node (t i) (a i)
  let u i := (q i).before (r i) (t i) (a i)
  have dim (i) : (d i).n = (q i).n := Digit.node_dim ..
  have g' : Given n x d :=
    ⟨readLine (m:=fun i => 2^t i) (f:=fun i j => ((q i).node (t i) j).data)
      g (defaultNode _) ha he,
      h.dimCode.poly.mono fun i => Nat.le_of_eq (dim i),fun _ => h.leaf_width ..⟩
  have z : Active n x d u := by
    refine ⟨g',hs.snd,fun i => Digit.current (hr i) (t i) (a i),?_⟩
    apply ((Small.const 3).pow h.dimCode.poly).le
    intro i
    rw [dim]
    exact Nat.le_trans (Digit.balance ..) (hv i)
  have w : speed d = speed q := funext fun i => congrArg pace (dim i)
  have p := z.step
  rw [w] at p
  let y i := (x i,(d i).step (u i))
  have v := (Fast.id (n:=n) y).snd
  apply (p.keep.finish ((v.fst.cons (hs.fst.attach _)).pair v.snd)).change
  intro i
  unfold Digit.state
  rw [Digit.stack_next]
  rfl

def run (h : Tree n x q t)
    (g : Fast n x (fun i => (q i).nodes (t i)))
    (ht : ∀ i, lanes (q i).n ≤ 2^t i) (hr : ∀ i, Full (q i).n (r i))
    (hv : ∀ i, volume (q i).n (r i) ≤ 3^(q i).n) (hg : Fast n x r) :
    Act n (speed q) x (fun i => (q i).stack (r i) (t i) (2^t i)) (base q) := by
  let m i := 2^t i
  let s i := (q i).state (r i) (t i)
  let f i := (q i).prices (r i) (t i)
  have hm : Known n x m := h.height.pow2
  have a : Fast n x (fun i => s i 0) := (Fast.nil x Table).pair hg
  have w : Act n (speed q) x (fun i => s i (m i)) (base q) := by
    apply ((hm.fast.pair a).withEnv).beforeAct
    apply Act.budget _ (h.leaf_cost ht hv)
    apply Act.loop (s:=s) (t:=f)
    let y (p : Tick m) := (p.2.val,s p.1 p.2.val)
    let X (p : Tick m) := (x p.1,y p)
    have u := (h.pull (fun p : Tick m => p.1)).attach y
    have z := (Fast.id (n:=fun p : Tick m => n p.1) X).snd
    exact u.visit (r:=fun p => r p.1) (g.tick m s) (fun _ => hr _) (fun _ => hv _)
      (z.fst.see ((hm.small.reindex Sigma.fst).le fun p => Nat.le_of_lt p.2.isLt))
      (fun p => p.2.isLt) z.snd
  exact w.finish (Fast.id _).fst

end Tree
end MSSC.Heavy
