module

public import RangeMode.ConcreteStore

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem labeling_spec {A xs m} (s : Sorted A xs m) {r : Tape}
    (hp : 0 < A.length) (h0 : r 0 = A.length) :
    ∃ u v, Keep 8 r u ∧ Positions.Correct A (occ A.length v) ∧
      Exec (cap A.length) labeling r m u v (2+12*A.length) := by
  let I := fun k a b => Keep 8 r a ∧ a 8 = k ∧ Previous A xs k a ∧ Stage A xs b k
  have init : I 0 (put r 8 0) m :=
    ⟨(Keep.self _ _).edit 8 _,by simp [put],fun _ _ h => by omega,stage_zero s⟩
  have step : ∀ k, 0 ≤ k → k < A.length → ∀ a b, I k a b →
      ∃ u v, I (k+1) u v ∧ Exec (cap A.length) place a b u v 11 := by
    intro k _ hk a b ha
    obtain ⟨ka,h8,hr,hs⟩ := ha
    obtain ⟨u,v,ku,hu,hh,hv,eu⟩ := place_spec hs (by rw [s.len]; exact hk)
      hr ((ka.eq 0).trans h0) h8
    exact ⟨u,v,⟨ka.chain ku,hu,hh,hv⟩,eu⟩
  obtain ⟨u,v,⟨ku,_,_,hv⟩,eu⟩ := repeatTo (x := R 8) (y := R 0)
    I (Nat.zero_le A.length) (fun _ _ _ _ _ ha =>
      ⟨⟨trivial,ha.2.1⟩,⟨trivial,(ha.1.eq 0).trans h0⟩⟩) step init
  refine ⟨u,v,ku,stage_done hv,(Exec.seq (assign (z := 0) ?_) eu).le (by omega)⟩
  unfold cap; msimp <;> omega

def positionProgram := radix ;;ₘ labeling

theorem built_positions {A : List Nat} {g b L : Nat} {r m : Tape}
    (h : Linear.Scale A.length g b L) (hr : Params A.length g b L r)
    (keys : ∀ x ∈ A, x < 2^(20*L)) (hm : Raw A m) :
    ∃ u v, Keep 8 r u ∧ Positions.Correct A (occ A.length v) ∧
      Exec (cap A.length) positionProgram r m u v (1014*(A.length*2^g)) := by
  obtain ⟨a,z,xs,ka,hs,es⟩ := radix_spec h hr keys hm
  obtain ⟨u,v,ku,hv,eu⟩ := labeling_spec hs h.hn ((ka.eq 0).trans hr.1)
  have ht := Nat.le_mul_of_pos_right A.length (Nat.pow_pos (by decide : 0 < 2) (n := g))
  have hn := h.hn
  exact ⟨u,v,ka.chain ku,hv,(es.seq eu).le (by omega)⟩

end RangeMode.Concrete
