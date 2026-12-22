module

public import RangeMode.ConcreteTables

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem samples_spec {A : List Nat} {g b L} (h : Linear.Scale A.length g b L)
    {m : Tape} (keys : ∀ x ∈ A, x < 2^(20*L))
    {r : Tape} (hr : Params A.length g b L r)
    (hm : Positions.Correct A (occ A.length m)) :
    ∃ u v, Keep 8 r u ∧ Positions.Correct A (occ A.length v) ∧ Prefix A (2^g) (2^b) v ∧
      Exec (cap A.length) samples r m u v (146*(A.length*2^g)) := by
  let I := fun k a z => Keep 8 r a ∧ a 8 = k ∧ Tables A (2^g) (2^b) k z
  have hi : I 0 (put r 8 0) m :=
    ⟨(Keep.self _ _).edit _ _,by simp [put],hm,fun _ hx => by omega,fun _ hx => by omega⟩
  have step : ∀ k, 0 ≤ k → k < 2^b → ∀ a z, I k a z →
      ∃ u v, I (k+1) u v ∧ Exec (cap A.length) listStep a z u v (5+30*A.length) := by
    intro k _ hk a z ha
    obtain ⟨u,v,ku,hu,hv,eu⟩ := list_step h keys (hr.keep ha.1) hk ha.2.1 ha.2.2
    exact ⟨u,v,⟨ha.1.chain ku,hu,hv⟩,eu⟩
  obtain ⟨u,v,⟨ku,_,hv⟩,eu⟩ := repeatTo (x := R 8) (y := R 6)
    I (Nat.zero_le (2^b)) (fun _ _ _ _ _ ha =>
      ⟨⟨trivial,ha.2.1⟩,⟨trivial,(hr.keep ha.1).2.2.2.1⟩⟩) step hi
  refine ⟨u,v,ku,hv.pos,hv.done,(Exec.seq (assign (z := 0) ?_) eu).le (samples_time h)⟩
  have hn := h.hn
  unfold cap; msimp <;> omega

end RangeMode.Concrete
