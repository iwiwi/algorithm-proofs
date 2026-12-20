module

public import Interval.PhysRope

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
variable {τ : Domain}

namespace Phys

def twist (h : Heap τ) (x y z : Point τ) (a b c d : Ptr τ) :=
  let left := fork h x a b
  let right := fork left.mem z c d
  fork right.mem y left.value right.value

def rotateL (h : Heap τ) (k : Point τ) (p q : Ptr τ) :=
  match peek h p with
  | .run _ => fork h k p q
  | .node _ _ _ x a b =>
    if ht h b ≤ ht h a then
      let s := fork h k b q
      fork s.mem x a s.value
    else
      match peek h b with
      | .node _ _ _ y c d => twist h x y k a c d q
      | _ => fork h k p q

def rotateR (h : Heap τ) (k : Point τ) (p q : Ptr τ) :=
  match peek h q with
  | .run _ => fork h k p q
  | .node _ _ _ x a b =>
    if ht h a ≤ ht h b then
      let s := fork h k p a
      fork s.mem x s.value b
    else
      match peek h a with
      | .node _ _ _ y c d => twist h k y x p c d b
      | _ => fork h k p q

def balance (h : Heap τ) (k : Point τ) (p q : Ptr τ) :=
  if ht h q+1 < ht h p then rotateL h k p q
  else if ht h p+1 < ht h q then rotateR h k p q
  else fork h k p q

variable {B d : Nat} {h : Heap τ} {p q a b : Ptr τ} {l r i j : Rope τ} {x y k : Point τ}

theorem twist_ok (ok : Clean B h) (le : d ≤ B) (u : Side x) (v : Side y) (w : Side k)
    (A : NamesR h p l) (D : NamesR h q r) (C : NamesR h a i) (F : NamesR h b j)
    (s : Width.Page d l) (t : Width.Page d r) (e : Width.Page d i) (f : Width.Page d j) :
    Wrote B d h (twist h x y k p q a b)
      (Rope.fork y (Rope.fork x l r) (Rope.fork k i j)) 3 := by
  have left := fork_ok ok le u A D s t
  have right := fork_ok left.grow.clean le w (left.grow.lift C) (left.grow.lift F) e f
  have z := fork_ok right.grow.clean le v (right.grow.lift left.root) right.root left.page right.page
  exact z.pre (left.grow.add right.grow) (by decide)

theorem rotateL_ok (ok : Clean B h) (le : d ≤ B) (key : Side k)
    (A : NamesR h p l) (D : NamesR h q r) (s : Width.Page d l) (t : Width.Page d r) :
    Wrote B d h (rotateL h k p q) (Rope.tiltL k l r) 3 := by
  have fallback := (fork_ok ok le key A D s t).le (by decide : 1 ≤ 3)
  cases A with
  | flat => exact fallback
  | rope get ll lr =>
    cases s with
    | node _ _ x a b =>
      simp only [rotateL,peek,get,Rope.tiltL,ht_eq lr,ht_eq ll]
      split
      · have y := fork_ok ok le key lr D b t
        exact (fork_ok y.grow.clean le x (y.grow.lift ll) y.root a y.page).pre y.grow (by decide)
      · cases lr with
        | flat => exact fallback
        | rope e lrl lrr =>
          cases b with
          | node _ _ y c f =>
            simp only [e]
            exact twist_ok ok le x y key ll lrl lrr D a c f t

theorem rotateR_ok (ok : Clean B h) (le : d ≤ B) (key : Side k)
    (A : NamesR h p l) (D : NamesR h q r) (s : Width.Page d l) (t : Width.Page d r) :
    Wrote B d h (rotateR h k p q) (Rope.tiltR k l r) 3 := by
  have fallback := (fork_ok ok le key A D s t).le (by decide : 1 ≤ 3)
  cases D with
  | flat => exact fallback
  | rope get rl rr =>
    cases t with
    | node _ _ x a b =>
      simp only [rotateR,peek,get,Rope.tiltR,ht_eq rl,ht_eq rr]
      split
      · have y := fork_ok ok le key A rl s a
        exact (fork_ok y.grow.clean le x y.root (y.grow.lift rr) y.page b).pre y.grow (by decide)
      · cases rl with
        | flat => exact fallback
        | rope e rll rlr =>
          cases a with
          | node _ _ y c f =>
            simp only [e]
            exact twist_ok ok le key y x A rll rlr rr s c f b

theorem balance_ok (ok : Clean B h) (le : d ≤ B) (key : Side k)
    (A : NamesR h p l) (D : NamesR h q r) (s : Width.Page d l) (t : Width.Page d r) :
    Wrote B d h (balance h k p q) (Rope.link k l r) 3 := by
  simp only [balance,Rope.link,ht_eq A,ht_eq D]
  split
  · exact rotateL_ok ok le key A D s t
  split
  · exact rotateR_ok ok le key A D s t
  · exact (fork_ok ok le key A D s t).le (by decide)

end Phys
end Interval.Live
