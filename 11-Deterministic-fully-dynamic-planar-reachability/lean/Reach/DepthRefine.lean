module
public import Reach.DepthMeter

@[expose] public section

/-! Refinement of the entire stack loop to recursively nested calls, including disjoint roots and repeated entries. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {S T U A D : State} {q : Job} {r : Stack}

theorem Run.todo_le (q : Run E S L T) : todo E T ≤ todo E S := by
  induction q with
  | nil => exact Nat.le_refl _
  | skip _ _ ih => exact ih
  | take _ _ _ a b =>
    exact Nat.le_trans b (Nat.le_trans (save_drop ..) (Nat.le_trans a (save_drop ..)))

theorem exists_run (E : Wave.Arcs) (S : State) (L : Wave.Arcs) : ∃ T, Run E S L T := by
  cases L with
  | nil => exact ⟨S,.nil _⟩
  | cons z R =>
    obtain ⟨p,x⟩ := z
    by_cases h : has S x
    · obtain ⟨T,q⟩ := exists_run E S R
      exact ⟨T,.skip h q⟩
    have k := charge E h p
    obtain ⟨U,q⟩ := exists_run E (enter S p x) (next E x)
    have u : todo E (leave U p x S.2) ≤ todo E S :=
      Nat.le_trans (save_drop ..) (Nat.le_trans q.todo_le (save_drop ..))
    obtain ⟨T,r⟩ := exists_run E (leave U p x S.2) R
    exact ⟨T,.take h q r⟩
termination_by 3*todo E S + 2*L.length
decreasing_by all_goals simp [next,requests]; all_goals omega

theorem Run.simulate (q : Run E S L T) (r : Stack) :
    finish E (S,L.map request ++ r) = finish E (T,r) := by
  induction q generalizing r with
  | nil => rfl
  | @skip S R T p x h q ih =>
    have k : (S.1.get x).isSome = true := h
    rw [List.map_cons,List.cons_append,finish_nonempty]
    simpa only [step,request,k,ite_true] using ih r
  | @take S R T U p x h a b i j =>
    have k : (S.1.get x).isSome ≠ true := h
    rw [List.map_cons,List.cons_append,finish_nonempty]
    simp only [step,request,ite_eq_right k,openCall]
    change finish E (enter S p x, (next E x).map request ++ close p x S.2 :: (R.map request ++ r)) = _
    rw [i,finish_nonempty]; exact j _

theorem actual (E L : Wave.Arcs) : Run E empty L (execute E L) := by
  obtain ⟨T,q⟩ := exists_run E empty L
  have h := q.simulate []
  rw [List.append_nil,finish_empty] at h
  rw [execute,h]; exact q

theorem initial_rank (E L : Wave.Arcs) :
    rank E (empty,L.map request) = 3*E.length + 2*L.length := by
  have h := batch L []
  rw [List.append_nil] at h
  have u : Wave.active E empty.1 = E :=
    List.filter_eq_self.mpr (by simp [empty,Tree.tip_get])
  simp [rank,h,todo,u]
  rfl

end Reach.DF
