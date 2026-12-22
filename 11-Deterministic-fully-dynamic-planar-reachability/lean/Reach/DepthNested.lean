module
public import Reach.DepthStable

@[expose] public section

/-! A trace indexed by the final dictionary. The numbers passed to the recursive calls partition the time axis. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {S T U A D : State} {q : Job} {r : Stack}

def old (A S : State) := ∀ x, has S x → has A x ∧ pre A x = pre S x ∧ pre A x < S.2

def recorded (A S T : State) := ∀ x, new S T x → has A x ∧ note A x = note T x

inductive Trace (A : State) (E : Wave.Arcs) : Nat → Wave.Arcs → Nat → Prop where
  | nil (i : Nat) : Trace A E i [] i
  | skip {i j : Nat} {R : Wave.Arcs} {p x : Nat} : has A x → pre A x < i → Trace A E i R j → Trace A E i ((p,x)::R) j
  | take {i j k : Nat} {R : Wave.Arcs} {p x : Nat} : has A x → note A x = (p,i,k) →
      Trace A E (i+1) (next E x) k → Trace A E (k+1) R j → Trace A E i ((p,x)::R) j

theorem Run.trace (h : Run E S L T) (m : old A S) (n : recorded A S T) :
    Trace A E S.2 L T.2 ∧ old A T := by
  induction h with
  | nil => exact ⟨.nil _,m⟩
  | @skip S R T p x h _ ih =>
    obtain ⟨a,b⟩ := ih m n
    exact ⟨.skip (m _ h).1 (m _ h).2.2 a,b⟩
  | @take S R T U p x h a b ia ib =>
    obtain ⟨d,g,t,y⟩ := emerged a b
    obtain ⟨f,v⟩ := n x ⟨h,t⟩
    have r := v.trans y
    have u : pre A x = S.2 := by rw [pre,r]
    have l : old A (enter S p x) := by
      intro w z
      rcases has_save.mp z with k|k
      · subst w
        exact ⟨f,by rw [u,pre,enter,note_save],by rw [u]; exact Nat.lt_succ_self _⟩
      have ne : x ≠ w := by rintro rfl; contradiction
      obtain ⟨c,e,o⟩ := m _ k
      exact ⟨c,by rw [e,pre,pre,enter,note_else ne],Nat.lt_trans o (Nat.lt_succ_self _)⟩
    have w : recorded A (enter S p x) U := by
      intro z k
      obtain ⟨p,q⟩ := first_fresh a b k
      obtain ⟨o,i⟩ := n _ p
      exact ⟨o,i.trans q⟩
    obtain ⟨ta,o⟩ := ia l w
    have k : old A (leave U p x S.2) := by
      intro z w
      rcases has_save.mp w with q|q
      · subst z
        exact ⟨f,by rw [u,pre,leave,note_save],by rw [u]; exact Nat.lt_succ_of_le (by omega)⟩
      by_cases e : x=z
      · subst z
        exact ⟨f,by rw [u,pre,leave,note_save],by rw [u]; exact Nat.lt_succ_of_le (by omega)⟩
      obtain ⟨f,t,v⟩ := o z q
      exact ⟨f,by rw [t,pre,pre,leave,note_else e],Nat.lt_trans v (Nat.lt_succ_self _)⟩
    obtain ⟨tb,s⟩ := ib k (fun _ q => n _ (rest_fresh a q))
    exact ⟨.take f r ta tb,s⟩

theorem complete (E L : Wave.Arcs) :
    Trace (execute E L) E 0 L (execute E L).2 ∧
      ∀ x, has (execute E L) x → pre (execute E L) x < (execute E L).2 := by
  obtain ⟨t,u⟩ := (actual E L).trace (A:=execute E L) (by simp [old,has,Wave.marked,empty,Tree.tip_get])
    (fun _ k => ⟨k.2,rfl⟩)
  exact ⟨t,fun x h => (u x h).2.2⟩

end Reach.DF
