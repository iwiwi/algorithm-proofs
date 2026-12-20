module

public import Interval.LivePlan

@[expose] public section

namespace Interval.Live
open Direct
variable {τ : Domain}

inductive Plan (τ : Domain) where
  | page (cmd : Action τ)
  | node (cut : Point τ) (l r : Plan τ)

inductive Divides (X : Times τ) (p : Pool) (f : Fresh) (A : List Nat)
    (F M : Rope.Picture) : Nat → Nat → Nat → Plan τ → Prop where
  | page {a b : Nat} {cmd : Action τ}
      (ab : a < b) (permit : Permit X p f A F M a (b-1) cmd) :
      Divides X p f A F M a b 1 (.page cmd)
  | node {a b i j : Nat} {k : Point τ} {l r : Plan τ}
      (low : k.Low X) (li : 4*i ≤ 3*(i+j)) (ri : 4*j ≤ 3*(i+j))
      (left : Divides X p f A F M a (k.val X) i l)
      (right : Divides X p f A F M (k.val X) b j r) :
      Divides X p f A F M a b (i+j) (.node k l r)

variable {X : Times τ} {a b n fuel : Nat} {p : Pool} {f : Fresh} {A : List Nat}
  {F M : Rope.Picture} {xs : Commands τ} {t : Plan τ}

theorem Divides.pos (s : Divides X p f A F M a b n t) : 1 ≤ n ∧ a < b := by
  induction s <;> omega

structure Median (τ : Domain) where
  plan : Plan τ
  rest : Commands τ
  ticks : Nat

def firstKey (xs : Commands τ) := (xs.head?.map Prod.fst).getD .bot

def gather : Nat → Nat → Commands τ → Median τ
  | 0, _, xs => ⟨.page .clear,xs,1⟩
  | d+1, n, xs =>
    if n ≤ 1 then ⟨.page ((xs.head?.map Prod.snd).getD .clear),xs.tail,1⟩
    else
      let l := gather d (n/2) xs
      let r := gather d (n-n/2) l.rest
      ⟨.node (firstKey l.rest) l.plan r.plan,r.rest,l.ticks+r.ticks+1⟩

theorem Spans.first (s : Spans X p f A F M a b xs) (pos : 0 < xs.length) (tail : Commands τ) :
    (firstKey (xs++tail)).Low X ∧ (firstKey (xs++tail)).val X = a := by
  cases s with
  | nil => simp at pos
  | cons h e _ _ _ => exact ⟨h,e⟩

theorem Spans.median (s : Spans X p f A F M a b xs) (len : xs.length = n)
    (pos : 0 < n) (enough : n ≤ fuel) (tail : Commands τ) :
    let v := gather fuel n (xs++tail)
    Divides X p f A F M a b n v.plan ∧ v.rest = tail ∧ v.ticks + 1 = 2*n := by
  induction fuel generalizing a b xs n tail with
  | zero => omega
  | succ d ih =>
    by_cases one : n ≤ 1
    · have e : n = 1 := by omega
      rw [e] at len ⊢
      cases s with
      | nil => contradiction
      | @cons a b c z cmd ys _ _ h act t =>
        have eq : ys = [] := by simpa using len
        subst ys
        cases t
        exact ⟨.page h act,rfl,rfl⟩
    let l := xs.take (n/2)
    let r := xs.drop (n/2)
    have sl : l.length = n/2 := by simp [l,len, Nat.min_eq_left (show n/2 ≤ n by omega)]
    have sr : r.length = n-n/2 := by simp [r,len]
    have eq : l++r = xs := List.take_append_drop _ _
    obtain ⟨c,left,right⟩ := Spans.split (xs:=l) (ys:=r) (eq.symm ▸ s)
    have ⟨ok,k⟩ := right.first (by omega) tail
    have ⟨lp,le,lc⟩ := ih left sl (by omega) (by omega) (r++tail)
    have ⟨rp,re,rc⟩ := ih right sr (by omega) (by omega) tail
    rw [← eq,List.append_assoc,gather,if_neg one]
    dsimp only
    rw [le]
    refine ⟨?_,re,by omega⟩
    rw [← k] at lp rp
    have div := Divides.node ok (by omega) (by omega) lp rp
    rwa [show n/2+(n-n/2) = n by omega] at div

end Interval.Live
