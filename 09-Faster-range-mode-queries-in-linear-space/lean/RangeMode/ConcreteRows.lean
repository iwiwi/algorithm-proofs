module

public import RangeMode.ConcreteCommit

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def buildRow := writeRaw ;;ₘ ranks ;;ₘ commitRow ;;ₘ set 8 (R 8 + K 1)
def rows := set 8 (K 0) ;;ₘ loop (R 8) (R 5) buildRow

theorem build_row {A g b L m} (h : Linear.Scale A.length g b L)
    {i} (hi : i < 2^g)
    {r : Tape} (hr : Params A.length g b L r) (h8 : r 8 = i)
    (hp : Placed A g b L m (i*stride (2^g) L)) :
    ∃ u v, Keep 8 r u ∧ u 8 = i+1 ∧ Placed A g b L v ((i+1)*stride (2^g) L) ∧
      Exec (cap A.length) buildRow r m u v (141*A.length) := by
  obtain ⟨a,x,ka,kx,hx,ex⟩ := raw_spec h hp.pos hr hi h8
  obtain ⟨z,w,kz,kw,hw,ew⟩ := ranks_spec h (Interior.raw_row A g b i) hx (hr.keep ka)
  have kr := ka.chain kz
  have hb := Nat.le_trans (Nat.mul_le_mul_right (stride (2^g) L) (Nat.le_of_lt hi)) (stride_fit h)
  have hp' := Placed.keep h hp hb (kx.chain kw (by unfold rawBase rankBase; omega))
  obtain ⟨u,v,ku,hv,eu⟩ := commit_spec h hi (hr.keep kr) ((kr.eq 8).trans h8) hw hp'
  have k := kr.chain ku
  have hu := (k.eq 8).trans h8
  have hn := h.hn
  have hs := h.small
  refine ⟨put u 8 (i+1),v,(k.short (by decide : 8 ≤ 9)).edit 8 _,by simp [put],hv,
    (ex.seq (ew.seq (eu.seq (assign ?_)))).le (by omega)⟩
  unfold cap; msimp <;> omega

theorem rows_spec {A : List Nat} {g b L} (h : Linear.Scale A.length g b L)
    {r m : Tape} (hr : Params A.length g b L r)
    (hm : Positions.Correct A (occ A.length m)) (hp : Prefix A (2^g) (2^b) m) :
    ∃ u v, Keep 8 r u ∧ Index A g b L v ∧
      Exec (cap A.length) rows r m u v (144*(A.length*2^g)) := by
  let I := fun i a z => Keep 8 r a ∧ a 8 = i ∧ Placed A g b L z (i*stride (2^g) L)
  have h0 : I 0 (put r 8 0) m :=
    ⟨(Keep.self _ _).edit _ _,by simp [put],hm,hp,fun _ _ _ h' => by omega⟩
  have step : ∀ i, 0 ≤ i → i < 2^g → ∀ a w, I i a w →
      ∃ u v, I (i+1) u v ∧ Exec (cap A.length) buildRow a w u v (141*A.length) := by
    intro i _ hi a w ha
    obtain ⟨u,v,ku,hu,hv,eu⟩ := build_row h hi (hr.keep ha.1) ha.2.1 ha.2.2
    exact ⟨u,v,⟨ha.1.chain ku,hu,hv⟩,eu⟩
  obtain ⟨u,v,⟨ku,_,hv⟩,eu⟩ := repeatTo (x := R 8) (y := R 5)
    I (Nat.zero_le _) (fun _ _ _ _ _ ha =>
      ⟨⟨trivial,ha.2.1⟩,⟨trivial,(hr.keep ha.1).2.2.1⟩⟩) step h0
  have hn := h.hn
  refine ⟨u,v,ku,hv.finish,(Exec.seq (assign (z := 0) ?_) eu).le ?_⟩
  · unfold cap; msimp <;> omega
  · have hs := Nat.le_mul_of_pos_left (2^g) hn
    have hg := Nat.le_mul_of_pos_right A.length (Nat.pow_pos (by decide : 0 < 2) (n := g))
    rw [Nat.sub_zero,Nat.mul_add,Nat.mul_left_comm (2^g) 141,Nat.mul_comm (2^g) A.length]
    omega

end RangeMode.Concrete
