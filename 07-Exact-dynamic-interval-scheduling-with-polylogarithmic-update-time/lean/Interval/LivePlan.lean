module

public import Interval.LiveTicks

@[expose] public section

namespace Interval.Live
open Direct
open Retention Score
variable {τ : Domain}

abbrev Commands (τ : Domain) := List (Point τ × Action τ)

inductive Spans (X : Times τ) (p : Pool) (f : Fresh) (A : List Nat)
    (F M : Rope.Picture) : Nat → Nat → Commands τ → Prop where
  | nil (a : Nat) : Spans X p f A F M a a []
  | cons {a b c : Nat} {z : Point τ} {cmd : Action τ} {xs : Commands τ}
      (low : z.Low X) (beginEq : z.val X = a) (ab : a < b)
      (permit : Permit X p f A F M a (b-1) cmd)
      (tail : Spans X p f A F M b c xs) :
      Spans X p f A F M a c ((z,cmd)::xs)

variable {X : Times τ} {B a b c i j : Nat} {p : Pool} {f : Fresh} {A : List Nat}
  {F M : Rope.Picture} {xs ys : Commands τ}

theorem Spans.append (s : Spans X p f A F M a b xs) (t : Spans X p f A F M b c ys) :
    Spans X p f A F M a c (xs++ys) := by
  induction s with
  | nil => exact t
  | cons h e le act _ ih => exact .cons h e le act (ih t)

theorem Spans.split (s : Spans X p f A F M a c (xs++ys)) :
    ∃ b, Spans X p f A F M a b xs ∧ Spans X p f A F M b c ys := by
  induction xs generalizing a with
  | nil => exact ⟨_,.nil _,s⟩
  | cons head xs ih =>
    cases s with
    | cons h e le act tail =>
      obtain ⟨b,left,right⟩ := ih tail
      exact ⟨_,.cons h e le act left,right⟩

structure Batch (τ : Domain) where
  actions : Commands τ
  leaves : Nat
  time : Nat

/-- Emit the right half first so that a left leaf can prepend one entry. -/
def emit (test : DecideAt τ) (clock : Tick.Price τ) :
    Nat → Point τ → Point τ → Commands τ → Batch τ
  | 0, _, _, tail => ⟨tail,0,1⟩
  | n+1, x, y, tail =>
    let t := 1 + clock x y
    match test x y with
    | .use c => ⟨(x,c)::tail,1,t⟩
    | .cut k =>
      let r := emit test clock n k y tail
      let l := emit test clock n x k.prev r.actions
      ⟨l.actions,l.leaves+r.leaves,t+l.time+r.time⟩

variable {w : Params} {test : DecideAt τ} {clock : Tick.Price τ} {why : Nat → Prop}

def Priced (w : Params) (clock : Tick.Price τ) :=
  ∀ x y, clock x y ≤ 300*line w

structure Emitted (X : Times τ) (w : Params) (p : Pool) (f : Fresh) (A : List Nat)
    (F M : Rope.Picture) (why : Nat → Prop) (a b : Nat)
    (tail : Commands τ) (out : Batch τ) : Prop where
  body : ∃ xs, Spans X p f A F M a (b+1) xs ∧ xs.length = out.leaves ∧ out.actions = xs ++ tail
  pos : 1 ≤ out.leaves
  cuts : out.leaves ≤ 1 + tally why a b
  work : out.time + (1+300*line w) ≤ out.leaves*(2*(1+300*line w))

theorem Correct.emit_ok (cert : Correct X B p f A F M why test) (cost : Priced w clock)
    {x y : Point τ} (sx : x.Low X) (sy : y.Ok X) (xy : x.val X ≤ y.val X)
    (yb : y.val X ≤ B) {n : Nat} (room : y.val X < x.val X + n) (tail : Commands τ) :
    Emitted X w p f A F M why (x.val X) (y.val X) tail (emit test clock n x y tail) := by
  induction n generalizing x y tail with
  | zero => omega
  | succ n ih =>
    have h := cert x y sx.ok sy xy yb
    have := cost x y
    rw [emit]
    cases act : test x y <;> rw [act,StepOK] at h
    case use cmd =>
      refine ⟨⟨_,.cons sx rfl (Nat.lt_succ_of_le xy) h (.nil _),rfl,rfl⟩,Nat.le_refl _,?_,?_⟩
      · simp
      · simp only [Nat.one_mul]; omega
    case cut k =>
      obtain ⟨low,xk,ky,cause⟩ := h
      obtain ⟨pred,eq⟩ := low.pred (by omega)
      have r := ih low sy ky yb (by omega) tail
      have l := ih sx pred (by omega) (by omega) (by omega) (emit test clock n k y tail).actions
      obtain ⟨zs,span,sz,ez⟩ := r.body
      obtain ⟨us,lspan,su,eu⟩ := l.body
      have budget := Fast.use_cut (show x.val X ≤ k.val X - 1 by omega)
        (show k.val X - 1 < y.val X by omega) cause
      rw [show k.val X - 1 = k.prev.val X by omega,eq] at budget
      rw [eq] at lspan
      refine ⟨⟨_,lspan.append span,?_,?_⟩,?_,?_,?_⟩
      · simp only [List.length_append,su,sz]
      · dsimp only
        rw [eu,ez,List.append_assoc]
      · dsimp only; have := l.pos; omega
      · dsimp only; have := l.cuts; have := r.cuts; omega
      · dsimp only; rw [Nat.add_mul]; have := l.work; have := r.work; omega

end Interval.Live
