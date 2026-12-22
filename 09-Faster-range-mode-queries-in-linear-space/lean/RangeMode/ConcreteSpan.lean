module

public import RangeMode.ConcreteRecover

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def span := high ;;ₘ lookup ;;ₘ cond (R 14) (R 13) skip (first ;;ₘ regain)

theorem span_spec {A : List Nat} {m : Tape} {g b L i j}
    (h : Linear.Scale A.length g b L) (hm : Index A g b L m)
    (hij : i ≤ j) (hj : j < 2^g) (hr : j*2^b ≤ A.length)
    {r : Tape} (ha : Aligned A.length g b L i j r) :
    ∃ u w, Keep 12 r u ∧ Holds w u ∧ Opt A (i*2^b) (j*2^b) w ∧
      Exec (cap A.length) span r m u m (Interior.spanTime g b L) := by
  have hi := Nat.lt_of_le_of_lt hij hj
  obtain ⟨v,kv,hv,ev⟩ := high_spec h hm.heavy hij hj ha
  obtain ⟨a,ka,hf,ea⟩ := lookup_spec h hm.rows hi hj (ha.keep kv)
  have kr := kv.chain ka
  let w := leader A g b i j (2^b)
  let F := Interior.raw A g b i j
  have hh : Interior.TopHeavy A (2^g) (i*2^b) (j*2^b) w := leader_spec h
  have he : max F w.freq = peak A (i*2^b) (j*2^b) := Interior.cap_max hh
  have hc : Holds w a := ⟨(ka.eq 12).trans hv.1,(ka.eq 13).trans hv.2⟩
  change a 14 = F at hf
  by_cases hb : F ≤ w.freq
  · have ht : LEtest (cap A.length) a m (R 14) (R 13) :=
      ⟨trivial,trivial,show a 14 ≤ a 13 by rw [hf,hc.2]; exact hb⟩
    rw [Nat.max_eq_right hb] at he
    exact ⟨a,w,kr,hc,⟨Nat.le_of_eq hh.eq,he⟩,
      (ev.seq (ea.seq (takeYes ht .skip))).le (by unfold Interior.spanTime; omega)⟩
  · have ht : LTtest (cap A.length) a m (R 13) (R 14) :=
      ⟨trivial,trivial,show a 13 < a 14 by rw [hf,hc.2]; omega⟩
    rw [Nat.max_eq_left (by omega)] at he
    have hp : 0 < F := by omega
    obtain ⟨x,k,kx,h15,h18,hik,hk,hc',hz,ex⟩ := first_spec h hm.rows hi hj
      (ha.keep kr) hf rfl hp
    obtain ⟨y,best,ky,sy,oy,ey⟩ := regain_spec h hm.pos (ha.keep (kr.chain kx))
      h15 h18 hp he.symm hik hk hr hc' hz
    exact ⟨y,best,(kr.chain kx).chain ky,sy,oy,
      (ev.seq (ea.seq (takeNo ht (ex.seq ey)))).le (by unfold Interior.spanTime; omega)⟩

end RangeMode.Concrete
