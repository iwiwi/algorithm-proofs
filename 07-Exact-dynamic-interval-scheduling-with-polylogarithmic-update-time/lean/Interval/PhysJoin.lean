module

public import Interval.PhysRotate

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
variable {τ : Domain}

namespace Phys

/-- Lockstep agreement on the decoded value and the entire evaluation
trace. At most three writes per visit, including dead path copies. -/
structure Drawn (B d : Nat) (h : Heap τ) (z : Op τ (Ptr τ)) (p : Proc (Rope τ)) : Prop where
  grow : Grows B h z.mem (3*p.code.time)
  root : NamesR z.mem z.value p.value
  page : Width.Page d p.value
  code : z.code = p.code

def mark {α : Type} (z : Op τ α) (t : Trace) : Op τ α := ⟨z.mem,z.value,t⟩

variable {B d : Nat} {h : Heap τ} {p q : Ptr τ} {l r : Rope τ} {k : Point τ}

theorem simple (ok : Clean B h) (le : d ≤ B) (key : Side k)
    (a : NamesR h p l) (b : NamesR h q r) (s : Width.Page d l) (t : Width.Page d r) :
    Drawn B d h (mark (fork h k p q) leaf) (.pure (Rope.fork k l r)) := by
  obtain ⟨g,x,y⟩ := fork_ok ok le key a b s t
  exact ⟨g.le (show 1 ≤ 3 by decide),x,y,rfl⟩

def melding (h : Heap τ) (k : Point τ) : Nat → Ptr τ → Ptr τ → Op τ (Ptr τ)
  | 0,p,q => mark (fork h k p q) leaf
  | n+1,p,q =>
    if ht h q+1 < ht h p then
      match peek h p with
      | .node _ _ _ x u v =>
        let z := melding h k n v q
        mark (balance z.mem x u z.value) (call z.code)
      | _ => mark (fork h k p q) leaf
    else if ht h p+1 < ht h q then
      match peek h q with
      | .node _ _ _ x u v =>
        let z := melding h k n p u
        mark (balance z.mem x z.value v) (call z.code)
      | _ => mark (fork h k p q) leaf
    else mark (fork h k p q) leaf

theorem melding_ok (ok : Clean B h) (le : d ≤ B) (key : Side k) (n : Nat)
    (a : NamesR h p l) (b : NamesR h q r) (s : Width.Page d l) (t : Width.Page d r) :
    Drawn B d h (melding h k n p q) (Eval.melding k n l r) := by
  induction n generalizing p q l r with
  | zero => exact simple ok le key a b s t
  | succ n ih =>
    rw [melding,Eval.melding.eq_def]
    simp only [ht_eq a,ht_eq b]
    have base := simple ok le key a b s t
    split
    · cases a with
      | flat => exact base
      | rope get ll lr =>
        cases s with
        | node _ _ x u v =>
          have z := ih lr b v t
          have y := balance_ok z.grow.clean le x (z.grow.lift ll) z.root u z.page
          simp only [peek,get]
          exact ⟨(z.grow.add y.grow).le (by simp only [call_time]; omega),
            y.root,y.page,by simp only [mark,z.code]⟩
    · split
      · cases b with
        | flat => exact base
        | rope get rl rr =>
          cases t with
          | node _ _ x u v =>
            have z := ih a rl s u
            have y := balance_ok z.grow.clean le x z.root (z.grow.lift rr) z.page v
            simp only [peek,get]
            exact ⟨(z.grow.add y.grow).le (by simp only [call_time]; omega),
              y.root,y.page,by simp only [mark,z.code]⟩
      · exact base

def joining (h : Heap τ) (k : Point τ) (p q : Ptr τ) :=
  melding h k (ht h p + ht h q + 1) p q

theorem joining_ok (ok : Clean B h) (le : d ≤ B) (key : Side k)
    (a : NamesR h p l) (b : NamesR h q r) (s : Width.Page d l) (t : Width.Page d r) :
    Drawn B d h (joining h k p q) (Eval.joining k l r) := by
  rw [joining,ht_eq a,ht_eq b]
  exact melding_ok ok le key _ a b s t

end Phys
end Interval.Live
