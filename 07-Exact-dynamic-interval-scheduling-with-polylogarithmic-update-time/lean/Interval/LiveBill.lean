module

public import Interval.LiveFork

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree)
variable {τ : Domain}


open Retention (Apply)

/-- A proof of allocation for one spatial traversal. The load bounds
all anchor lists used here. Even a node skipped by all three high-page
projections costs a record when it is rebuilt. -/
inductive Bill (X : Times τ) (f : Fresh) :
    Fence τ → Tree τ → Pool τ.T → Pool τ.T → Nat → Nat → Prop where
  | idle {z t p q a cost} (small : cost ≤ 1) : Bill X f z t p q a cost
  | node {z m x l r p q a b c i j h cost}
      (left : Bill X f z l (lower x p) (lower x q) b i)
      (right : Bill X f (some x) r (upper x p) (upper x q) c j)
      (cap : b+c ≤ a) (pos : 0 < a)
      (charge : ∀ d, a ≤ d → ∃ w,
        Apply d (widths ((bound z).val X) (image X p) (image X q) f) w ∧ h ≤ 4096*w)
      (sum : cost ≤ 1+i+j+h) :
      Bill X f z (.node m x l r) p q a cost

variable {X : Times τ} {z : Fence τ} {t l r : Tree τ} {x : Token τ}
  {a b c m i j h k : Nat} {p q : Pool τ.T} {f : Fresh} {A : List Nat}

theorem Bill.fork (left : Bill X f z l (lower x p) (lower x q) b i)
    (right : Bill X f (some x) r (upper x p) (upper x q) c j)
    (cap : b+c ≤ A.length) (pos : 0 < A.length)
    (pay : HeapOK ((bound z).val X) (image X p) (image X q) f A h)
    (sum : k ≤ 1+i+j+h) :
    Bill X f z (.node m x l r) p q A.length k :=
  .node left right cap pos pay sum

theorem Bill.more (e : Bill X f z t p q a i) (le : a ≤ b) :
    Bill X f z t p q b i := by
  cases e with
  | idle small => exact .idle small
  | node l r cap pos pay sum =>
    exact .node l r (Nat.le_trans cap le) (Nat.lt_of_lt_of_le pos le)
      (fun d db => pay d (Nat.le_trans le db)) sum

theorem Bill.routeL (e : Bill X f z l (lower x p) (lower x q) b i)
    (le : b ≤ a) (pos : 0 < a) :
    Bill X f z (.node m x l r) p q a (1+i) :=
  .node e (.idle (a:=0) (cost:=0) (by decide)) le pos
    (h:=0) (fun _ _ => zero_heap _ _ _) (Nat.le_refl _)

theorem Bill.routeR (e : Bill X f (some x) r (upper x p) (upper x q) b i)
    (le : b ≤ a) (pos : 0 < a) :
    Bill X f z (.node m x l r) p q a (1+i) :=
  .node (.idle (a:=0) (cost:=0) (by decide)) e (by omega) pos
    (h:=0) (fun _ _ => zero_heap _ _ _) (Nat.le_refl _)

theorem Bill.split (e : Bill X f z (.node m x l r) p q a k) :
    ∃ b c i j h, Bill X f z l (lower x p) (lower x q) b i ∧
      Bill X f (some x) r (upper x p) (upper x q) c j ∧ b+c ≤ a ∧
      (∀ d, a ≤ d → ∃ w,
        Apply d (widths ((bound z).val X) (image X p) (image X q) f) w ∧ h ≤ 4096*w) ∧
      (k ≤ 1 ∨ (0 < a ∧ k ≤ 1+i+j+h)) := by
  cases e with
  | idle small =>
    exact ⟨0,0,0,0,0,.idle (by decide),.idle (by decide),Nat.zero_le _,
      fun _ _ => zero_heap _ _ _,.inl small⟩
  | node l r cap pos pay sum => exact ⟨_,_,_,_,_,l,r,cap,pay,.inr ⟨pos,sum⟩⟩

end Interval.Live
