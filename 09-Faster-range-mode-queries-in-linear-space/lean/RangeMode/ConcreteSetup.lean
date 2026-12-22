module

public import RangeMode.ConcreteScale

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem sizes_spec {n g b L : Nat} {r m : Tape} (h : Linear.Scale n g b L)
    (h0 : r 0 = n) (h3 : r 3 = 2^L) (h4 : r 4 = L) (h5 : r 5 = 2^g) :
    ∃ u, Keep 5 r u ∧ Params n g b L u ∧ Exec (cap n) sizes r m u m 2 := by
  let v := put (put r 6 (2^b)) 7 (stride (2^g) L)
  have kv : Keep 5 r v := ((Keep.self r _).edit 6 _).edit 7 _
  have hv : Params n g b L v :=
    ⟨h0,h4,h5,by simp [v,put],by simp [v,put]⟩
  have hn := h.hn
  have hs := h.small
  have hb : 2^L/2^g = 2^b := by
    rw [← h.product,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  have hc := Nat.div_le_self (2*2^g) L
  have ht : stride (2^g) L = 2*2^g/L+1 := rfl
  refine ⟨v,kv,hv,.seq (assign (z := 2^b) ?_) (assign (z := stride (2^g) L) ?_)⟩
  all_goals unfold cap; msimp <;> omega

theorem setup_spec {n g b L : Nat} {r m : Tape} (h : Linear.Scale n g b L)
    (hL : L = n.log2+1) (hg : g = Linear.grid L) (h0 : r 0 = n) :
    ∃ u, Keep 3 r u ∧ Params n g b L u ∧ Exec (cap n) setup r m u m (20*L) := by
  obtain ⟨a,ka,h4,h3,ea⟩ := bits_spec (j := 4) (k := 3) (m := m)
    h.hn h.hn (by omega) (by decide) (by decide) (by decide) h0
  rw [← hL] at h4 h3 ea
  obtain ⟨v,kv,h6,_,ev⟩ := bits_spec (j := 6) (k := 5) (m := m)
    h.hn h.hl h.small.2.2 (by decide) (by decide) (by decide) h4
  obtain ⟨w,kw,h5,ew⟩ := makeGrid_spec (m := m) h hg ((kv.eq 4).trans h4) h6
  have k := kv.chain kw
  obtain ⟨u,ku,hu,eu⟩ := sizes_spec (m := m) h
    ((k.eq 0).trans ((ka.eq 0).trans h0)) ((k.eq 3).trans h3) ((k.eq 4).trans h4) h5
  have hl := h.hl
  have ht := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le (Nat.ne_of_gt hl))
  have hp := h.split
  exact ⟨u,ka.chain (k.chain ku),hu,(ea.seq (ev.seq (ew.seq eu))).le (by omega)⟩

end RangeMode.Concrete
