module

public import RangeMode.ConcreteMark

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def RankRow (n s L : Nat) (f : Nat → Nat) (m : Tape) :=
  RowPart m (rankBase n) (stride s L * L + 1) (Unary.rank s f)

theorem ranks_spec {A : List Nat} {g b L} (h : Linear.Scale A.length g b L)
    {m : Tape} {f : Nat → Nat} (hf : Unary.Row (2^g) f)
    (hm : RowPart m (rawBase A.length) (2^g+1) f)
    {r : Tape} (hr : Params A.length g b L r) :
    ∃ u v, Keep 9 r u ∧ Keep (rankBase A.length) m v ∧ RankRow A.length (2^g) L f v ∧
      Exec (cap A.length) ranks r m u v (46*A.length) := by
  let I := fun p a v =>
    Keep 9 r a ∧ Keep (rankBase A.length) m v ∧ a 9 = p ∧ a 12 = Unary.rank (2^g) f p ∧
    RowPart v (rankBase A.length) p (Unary.rank (2^g) f)
  let N := stride (2^g) L * L
  have hn := h.hn
  have hp : N ≤ 6*A.length := pmax h
  have hs := h.small
  have init : I 0 (put (put r 9 0) 12 0) m :=
    ⟨((Keep.self _ _).edit 9 _).edit 12 _,Keep.self _ _,by simp [put],
      by simp [put,Unary.rank],fun _ h' => by omega⟩
  have guard : ∀ p, 0 ≤ p → p ≤ N → ∀ a v, I p a v →
      Good (cap A.length) a v (R 9) p ∧ Good (cap A.length) a v (R 7 * R 4) N := by
    intro p _ _ a v ha
    have h7 := (hr.keep ha.1).2.2.2.2
    have h4 := (hr.keep ha.1).2.1
    refine ⟨⟨trivial,ha.2.2.1⟩,?_⟩
    unfold N at hp ⊢
    unfold cap; msimp <;> omega
  have step : ∀ p, 0 ≤ p → p < N → ∀ a v, I p a v →
      ∃ u w, I (p+1) u w ∧ Exec (cap A.length) rankStep a v u w 6 := by
    intro p _ hx a v ha
    obtain ⟨ka,kv,h9,h12,hv⟩ := ha
    have hra := hr.keep ka
    let w := put v (rankBase A.length+p) (Unary.rank (2^g) f p)
    have kw : Keep (rankBase A.length) m w := kv.edit _ _ (Nat.le_add_right _ _)
    have ew := logRank_spec (m := v) hn (Nat.le_trans (Nat.le_of_lt hx) hp) hra.1 h9 h12
    obtain ⟨u,ku,hu,eu⟩ := checkMark_spec h hf
      (hm.keep kw (by unfold rankBase rawBase; omega)) hra h9 h12
    have h9' := (ku.eq 9).trans h9
    refine ⟨put u 9 (p+1),w,⟨(ka.chain ku).edit 9 _,kw,by simp [put],hu,hv.next⟩,
      ew.seq (eu.seq (assign ?_))⟩
    unfold cap; msimp <;> omega
  obtain ⟨u,v,⟨ku,kv,h9,h12,hv⟩,eu⟩ := repeatTo I (Nat.zero_le _) guard step init
  have ev := logRank_spec (m := v) hn hp ((hr.keep ku).1) h9 h12
  refine ⟨u,_,ku,kv.edit _ _ (Nat.le_add_right _ _),hv.next,
    (Exec.seq (assign (z := 0) ?_) (.seq (assign (z := 0) ?_) (eu.seq ev))).le (by omega)⟩
  all_goals unfold cap; msimp <;> omega

end RangeMode.Concrete
