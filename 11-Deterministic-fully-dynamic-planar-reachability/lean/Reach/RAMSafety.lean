module
public import Reach.PollDriver

@[expose] public section

/-! Audit the operational semantics. Successful executions are unique, all reachable words fit, and cells outside the declared address interval remain zero. -/
namespace Reach.Model
variable {n t u i j a b w s k : Nat} {M N Q : Mem} {p : Code}
  {G : Graph n} {o : Op n} {L : List (Fin n × Fin n)}

theorem Run.unique (r : Run p w s i M t N) (h : Run p w s i M u Q) :
    t = u ∧ N = Q := by
  induction r generalizing u Q <;> cases h <;> grind

structure InSpace (w s : Nat) (M : Mem) : Prop where
  words : Word.Safe w M
  empty : ∀ i, s ≤ i → M i = 0

theorem InSpace.put (q : InSpace w s M) (m : i < s) (l : j < 2^w) : InSpace w s (Model.put M i j) :=
  ⟨q.words.put _ l,fun a b => by rw [Model.put,ite_eq_right (show a ≠ i by omega),q.empty a b]⟩

theorem Run.preserves (r : Run p w s i M t N) (q : InSpace w s M) : InSpace w s N := by
  induction r with
  | done => exact q
  | const _ m _ ih => exact ih (q.put m (Nat.mod_lt _ (Nat.pow_pos (by decide))))
  | read _ m _ _ _ ih => exact ih (q.put m (q.words _))
  | write _ _ _ m _ ih => exact ih (q.put m (q.words _))
  | «calc» _ m _ _ _ ih => exact ih (q.put m (Nat.mod_lt _ (Nat.pow_pos (by decide))))
  | test _ _ _ _ ih => exact ih q

theorem input_fits (m : 5+n ≤ s) (v : s ≤ 2^w) (l : 5+2*L.length ≤ s) :
    InSpace w s (input L) := by
  refine ⟨Word.input_safe _ (by omega) (by omega),?_⟩
  intro i h
  have d := Word.flat_len (Word.raw L)
  rw [Word.raw_eq,Word.raw_length] at d
  unfold input
  rw [List.getElem?_eq_none (by rw [List.length_append,d]; simp; omega)]
  rfl

theorem InSpace.command (q : InSpace w s M) (m : 5+n ≤ s) (v : s ≤ 2^w) (o : Op n) :
    InSpace w s (Model.command M o) := by
  apply InSpace.put _ (by omega) (Nat.lt_trans o.b.isLt (by omega))
  apply InSpace.put _ (by omega) (Nat.lt_trans o.a.isLt (by omega))
  apply q.put (by omega)
  cases o.kind <;> dsimp <;> omega

end Reach.Model
