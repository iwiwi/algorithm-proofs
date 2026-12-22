module

public import RangeMode.ConcreteFill

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem fill_spec {A : List Nat} {g b L} (h : Linear.Scale A.length g b L)
    {m : Tape} (hm : Positions.Correct A (occ A.length m))
    {r : Tape} (hr : Params A.length g b L r)
    {p q} (hp : 5*A.length ≤ p) (hp' : p ≤ 32*A.length)
    (h10 : r 10 = p) (h16 : r 16 = q) (row : Bool) :
    ∃ u v, Keep 9 r u ∧ Keep p m v ∧
      RowPart v p (if row then 2^g+1 else 2^g) (atGrid A row (2^g) (2^b) q) ∧
      Exec (cap A.length) (fill row) r m u v (30*A.length) := by
  let a := put (put (put r 9 0) 13 0) 14 0
  have hi : Filling A g b row q p r m 0 a m := by
    refine ⟨(((Keep.self r _).edit 9 _).edit 13 _).edit 14 _,Keep.self _ _,
      by simp [a,put],h10,?_,by simp [a,put],h16,fun _ hx => by omega⟩
    cases row <;> simp [quantity,a,put,empty_peak A (Nat.zero_le _)]
  have hg := h.small
  have hn := h.hn
  obtain ⟨u,v,hu,eu⟩ := repeatTo (x := R 9) (y := R 5) (Filling A g b row q p r m)
    (Nat.zero_le (2^g))
    (fun _ _ _ _ _ ht => ⟨⟨trivial,ht.id⟩,⟨trivial,(ht.regs.eq 5).trans hr.2.2.1⟩⟩)
    (fun _ _ hj _ _ ht => fill_step h hm hr hp hp' hj ht) hi
  have last' : ∃ w, Keep p m w ∧
      RowPart w p (if row then 2^g+1 else 2^g) (atGrid A row (2^g) (2^b) q) ∧
      Exec (cap A.length) (if row then emitValue row else skip) u v u w 2 := by
    cases row
    · exact ⟨v,hu.mem,hu.written,Exec.skip.le (by decide)⟩
    · exact ⟨_,hu.mem.edit (p+2^g) _ (Nat.le_add_right _ _),hu.written.next,
        emitValue_spec (by unfold cap; omega) ((hu.regs.eq 5).trans hr.2.2.1)
        hu.id hu.dest hu.count true⟩
  obtain ⟨w,kw,hw,ew⟩ := last'
  refine ⟨u,w,hu.regs,kw,hw,(Exec.seq (assign (z := 0) ?_)
    (.seq (assign (z := 0) ?_) (.seq (assign (z := 0) ?_) (eu.seq ew)))).le (fill_time h)⟩
  all_goals unfold cap; msimp <;> omega

end RangeMode.Concrete
