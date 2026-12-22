module

public import RangeMode.ConcretePartial

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem chunk_step {A g b L m} (h : Linear.Scale A.length g b L)
    {i d} (hi : i < 2^g) (hd : d < stride (2^g) L)
    {r : Tape} (hr : Params A.length g b L r) (h8 : r 8 = i) (h9 : r 9 = d)
    (hm : RankRow A.length (2^g) L (Interior.raw A g b i) m)
    (hp : Placed A g b L m (i*stride (2^g) L+d)) :
    ∃ u v, Keep 9 r u ∧ u 9 = d+1 ∧ RankRow A.length (2^g) L (Interior.raw A g b i) v ∧
      Placed A g b L v (i*stride (2^g) L+(d+1)) ∧
      Exec (cap A.length) chunkStep r m u v (6+3*L) := by
  obtain ⟨a,ka,ha,ea⟩ := pack_spec h hm hd hr h9
  have h9' := (ka.eq 9).trans h9
  have ev := storeChunk_spec h hm hi hd (hr.keep ka) ((ka.eq 8).trans h8) h9'
  rw [ha] at ev
  have ht := Nat.lt_of_lt_of_le (pair_lt hi hd) (stride_fit h)
  have hn := h.hn
  have hb := Nat.le_mul_of_pos_left (stride (2^g) L) (Nat.pow_pos (by decide : 0 < 2) (n := g))
  have hf := stride_fit h
  refine ⟨put a 9 (d+1),_,(ka.short (by decide : 9 ≤ 10)).edit 9 _,by simp [put],
    hm.after ht,by rw [← Nat.add_assoc]; exact Placed.step h hi hd hp,
    (ea.seq (ev.seq (assign ?_))).le (by omega)⟩
  unfold cap; msimp <;> omega

theorem commit_time {n g b L} (h : Linear.Scale n g b L) :
    1+(1+(stride (2^g) L-0)*(1+(6+3*L))) ≤ 62*n := by
  have hp := pmax h
  have hn := h.hn
  have hb := Nat.le_mul_of_pos_right (stride (2^g) L) h.hl
  rw [Nat.sub_zero,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (stride (2^g) L) 3]
  omega

theorem commit_spec {A g b L m} (h : Linear.Scale A.length g b L)
    {i} (hi : i < 2^g)
    {r : Tape} (hr : Params A.length g b L r) (h8 : r 8 = i)
    (hm : RankRow A.length (2^g) L (Interior.raw A g b i) m)
    (hp : Placed A g b L m (i*stride (2^g) L)) :
    ∃ u v, Keep 9 r u ∧ Placed A g b L v ((i+1)*stride (2^g) L) ∧
      Exec (cap A.length) commitRow r m u v (62*A.length) := by
  let I := fun d a w => Keep 9 r a ∧ a 9 = d ∧
    RankRow A.length (2^g) L (Interior.raw A g b i) w ∧ Placed A g b L w (i*stride (2^g) L+d)
  have h0 : I 0 (put r 9 0) m := ⟨(Keep.self _ _).edit _ _,by simp [put],hm,hp⟩
  have step : ∀ d, 0 ≤ d → d < stride (2^g) L → ∀ a w, I d a w →
      ∃ u v, I (d+1) u v ∧ Exec (cap A.length) chunkStep a w u v (6+3*L) := by
    intro d _ hd a w ha
    obtain ⟨ka,h9,hw,hp'⟩ := ha
    obtain ⟨u,v,ku,hu,hv,pv,eu⟩ := chunk_step h hi hd (hr.keep ka)
      ((ka.eq 8).trans h8) h9 hw hp'
    exact ⟨u,v,⟨ka.chain ku,hu,hv,pv⟩,eu⟩
  obtain ⟨u,v,⟨ku,_,_,hv⟩,eu⟩ := repeatTo (x := R 9) (y := R 7)
    I (Nat.zero_le _) (fun _ _ _ _ _ ha =>
      ⟨⟨trivial,ha.2.1⟩,⟨trivial,(hr.keep ha.1).2.2.2.2⟩⟩) step h0
  have hn := h.hn
  rw [Nat.succ_mul]
  refine ⟨u,v,ku,hv,(Exec.seq (assign (z := 0) ?_) eu).le (commit_time h)⟩
  unfold cap; msimp <;> omega

end RangeMode.Concrete
