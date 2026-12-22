module

public import RangeMode.ConcreteGrowth

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def grow (row : Bool) := loop (R 14) ((R 9 + K 1)*R 6) (tick row ;;ₘ set 14 (R 14 + K 1))

theorem grow_spec {A : List Nat} {g b L} (h : Linear.Scale A.length g b L)
    {m : Tape} (hm : Positions.Correct A (occ A.length m))
    {r : Tape} (hr : Params A.length g b L r) {q j}
    (hj : j < 2^g) (h9 : r 9 = j) (h16 : r 16 = q)
    (row : Bool) (h14 : r 14 = j*2^b) (h13 : r 13 = quantity A row q (j*2^b)) :
    ∃ u, Keep 13 r u ∧ u 16 = q ∧ u 14 = (j+1)*2^b ∧ u 13 = quantity A row q ((j+1)*2^b) ∧
      Exec (cap A.length) (grow row) r m u m (1+7*2^b) := by
  let I := fun t a => Keep 13 r a ∧ a 16 = q ∧ a 14 = t ∧ a 13 = quantity A row q t
  have hi : I (j*2^b) r := ⟨Keep.self _ _,h16,h14,h13⟩
  have hn := h.hn
  have hs := h.small
  have ht := grid_fit h (show j+1 ≤ 2^g from hj)
  have guard : ∀ t, j*2^b ≤ t → t ≤ (j+1)*2^b → ∀ a, I t a →
      Good (cap A.length) a m (R 14) t ∧
      Good (cap A.length) a m ((R 9 + K 1)*R 6) ((j+1)*2^b) := by
    intro t _ _ a ha
    have h9' := (ha.1.eq 9).trans h9
    have h6' := (ha.1.eq 6).trans hr.2.2.2.1
    refine ⟨⟨trivial,ha.2.2.1⟩,?_⟩
    unfold cap; msimp <;> omega
  have step : ∀ t, j*2^b ≤ t → t < (j+1)*2^b → ∀ a, I t a →
      ∃ u, I (t+1) u ∧ Exec (cap A.length) (tick row ;;ₘ set 14 (R 14 + K 1)) a m u m 6 := by
    intro t _ hlt a ha
    obtain ⟨ka,eq,e14,e13⟩ := ha
    obtain ⟨u,ku,h13',h14',h16',eu⟩ := tick_spec hm ((ka.eq 0).trans hr.1) e14 eq row e13
    have he := h14'.trans e14
    refine ⟨put u 14 (t+1),⟨(ka.chain ku).edit 14 _,h16'.trans eq,by simp [put],h13'⟩,
      eu.seq (assign ?_)⟩
    unfold cap; msimp <;> omega
  obtain ⟨u,⟨ku,e16,e14,e13⟩,eu⟩ := repeatReg I (Nat.mul_le_mul_right _ (Nat.le_succ j)) guard step hi
  exact ⟨u,ku,e16,e14,e13,eu.le (by rw [Nat.succ_mul j,Nat.add_sub_cancel_left]; omega)⟩

end RangeMode.Concrete
