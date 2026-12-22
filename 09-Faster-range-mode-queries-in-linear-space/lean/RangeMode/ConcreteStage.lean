module

public import RangeMode.ConcreteScatter

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem Stage.step {A xs m k} (s : Stage A xs m k) (hk : k < xs.length) :
    Stage A xs (scatter m A.length k xs[k] (Positions.base A (Positions.key A xs[k]))) (k+1) := by
  have h := s.toSorted
  have hn : k < A.length := Nat.lt_of_lt_of_eq hk h.len
  have hi := h.bound (List.getElem_mem hk)
  have hc := h.cell hk
  have ha := (h.key_range hk).1
  have he := h.endAt hk
  have hb := hc
  unfold Positions.cell at hb
  refine ⟨⟨?_,?_,h.perm,h.lt⟩,?_,?_,?_,?_⟩
  · intro j hj
    simp (disch := omega) only [scatter,put,ite_eq_right,h.raw j hj]
  · intro j hj
    unfold baseIn
    have ht : m (48*A.length+j) = xs[j] := h.map j hj
    simp (disch := omega) only [scatter,put,ite_eq_right,ht]
  · intro j hj hjk
    by_cases hj' : j = xs[k]
    · subst j
      simp (disch := omega) only [scatter,put,ite_eq_right,ite_true]
    · have hne : Positions.cell A j ≠ k := by
        intro ht
        have hu := (Positions.scatter hj).2
        rw [ht,he] at hu
        omega
      have ht := s.start j hj (by omega)
      simp (disch := omega) only [scatter,put,ite_eq_right,ht]
  · intro j hj hjk
    by_cases hj' : j = xs[k]
    · subst j
      simp (disch := omega) only [scatter,put,ite_eq_right,ite_true]
      omega
    · have hne : Positions.cell A j ≠ k := by
        intro ht
        have hu := (Positions.scatter hj).2
        rw [ht,he] at hu
        omega
      have ht := s.ord j hj (by omega)
      simp (disch := omega) only [scatter,put,ite_eq_right,ht]
  · intro j hj
    by_cases hj' : j = k
    · subst j
      simp [scatter,put,he]
    · have ht := s.ends j (by omega)
      simp (disch := omega) only [scatter,put,ite_eq_right,ht]
  · intro x hx hsize
    have ht := stage_size s hk hx hsize
    dsimp only at ht
    by_cases he' : Positions.base A x = Positions.base A (Positions.key A xs[k])
    · rw [ite_eq_left he'] at ht
      simp (disch := omega) only [scatter,put,ite_eq_right,ite_eq_left (congrArg (2*A.length+·) he'),ht]
    · rw [ite_eq_right he'] at ht
      simp (disch := omega) only [scatter,put,ite_eq_right,ht]

end RangeMode.Concrete
