module

public import RangeMode.ConcreteList

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def listStep :=
  readSample ;;ₘ write (K 5 * R 0 + R 8) (R 16) ;;ₘ
  set 10 (K 7 * R 0 + R 8 * R 5) ;;ₘ fill false ;;ₘ set 8 (R 8 + K 1)

def samples := set 8 (K 0) ;;ₘ loop (R 8) (R 6) listStep

theorem list_step {A : List Nat} {g b L} (h : Linear.Scale A.length g b L)
    {m : Tape} (keys : ∀ x ∈ A, x < 2^(20*L))
    {r : Tape} (hr : Params A.length g b L r)
    {k} (hk : k < 2^b) (h8 : r 8 = k) (hm : Tables A (2^g) (2^b) k m) :
    ∃ u v, Keep 8 r u ∧ u 8 = k+1 ∧ Tables A (2^g) (2^b) (k+1) v ∧
      Exec (cap A.length) listStep r m u v (5+30*A.length) := by
  let x := sample A (2^g) k
  let addr := countArea A.length (2^g) k
  let a := put r 16 x
  let z := put m (keyArea A.length k) x
  let w := put a 10 addr
  have ka : Keep 9 r a := (Keep.self r 9).edit 16 _
  have kw : Keep 9 r w := ka.edit 10 _
  have kz : Keep (5*A.length) m z := (Keep.self m _).edit _ _ (Nat.le_add_right _ _)
  have he := h.small
  have hn := h.hn
  have hs : k * 2^g ≤ 2*A.length :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hk)) (by rw [h.product]; exact h.high)
  have ea : Exec (cap A.length) readSample r m a m 2 := readSample_spec h hm.pos keys hr hk h8
  have h0 := (ka.eq 0).trans hr.1
  have h5 := (ka.eq 5).trans hr.2.2.1
  have h8' := (ka.eq 8).trans h8
  have h16 : a 16 = x := by simp [a,put]
  have ez : Exec (cap A.length) (write (K 5 * R 0 + R 8) (R 16)) a m a z 1 := by
    unfold z keyArea
    apply store
    unfold cap; msimp <;> omega
  have ew : Exec (cap A.length) (set 10 (K 7 * R 0 + R 8 * R 5)) a z w z 1 := by
    apply assign
    unfold addr countArea cap; msimp <;> omega
  have h10 : w 10 = addr := by simp [w,put]
  obtain ⟨u,v,ku,kv,hv,eu⟩ := fill_spec h (pos_keep hm.pos kz (Nat.le_refl _))
    (hr.keep kw) (p := addr) (q := x) (by unfold addr countArea; omega)
    (by unfold addr countArea; omega) h10 h16 false
  have kr := kw.chain ku
  have hu := (kr.eq 8).trans h8
  refine ⟨put u 8 (k+1),v,(kr.short (by decide : 8 ≤ 9)).edit 8 _,by simp [put],
    hm.next (by omega) kv hv,(ea.seq (ez.seq (ew.seq (eu.seq (assign ?_))))).le (by omega)⟩
  unfold cap; msimp <;> omega

theorem samples_time {n g b L} (h : Linear.Scale n g b L) :
    1+(1+(2^b-0)*(1+(5+30*n))) ≤ 146*(n*2^g) := by
  have hb : 2^b ≤ 4*2^g := Nat.le_trans (Nat.le_mul_of_pos_right _ h.hl) h.right
  have hn := h.hn
  have hp : 0 < 2^g := Nat.pow_pos (by decide)
  have hg := Nat.le_mul_of_pos_left (2^g) hn
  have ht := Nat.mul_le_mul hb (show 1+(5+30*n) ≤ 36*n by omega)
  rw [show 4*2^g*(36*n) = 144*(n*2^g) by grind] at ht
  rw [Nat.sub_zero]
  omega

end RangeMode.Concrete
