module

public import RangeMode.ConcreteMarks

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem checkMark_spec {A : List Nat} {g b L} (h : Linear.Scale A.length g b L)
    {m : Tape} {f : Nat → Nat} (hf : Unary.Row (2^g) f)
    (hm : RowPart m (rawBase A.length) (2^g+1) f)
    {r : Tape} (hr : Params A.length g b L r)
    {p} (h9 : r 9 = p) (h12 : r 12 = Unary.rank (2^g) f p) :
    ∃ u, Keep 12 r u ∧ u 12 = Unary.rank (2^g) f (p+1) ∧
      Exec (cap A.length) checkMark r m u m 4 := by
  let j := Unary.rank (2^g) f p
  change r 12 = j at h12
  have hs := h.small
  have hn := h.hn
  have h0 := hr.1
  have h5 := hr.2.2.1
  rw [Unary.rank]
  change ∃ u, Keep 12 r u ∧ u 12 = (if j ≤ 2^g ∧ j+f j = p then j+1 else j) ∧ _
  unfold checkMark markAt
  by_cases hj : j ≤ 2^g
  · have h1 : LEtest (cap A.length) r m (R 12) (R 5) :=
      ⟨trivial,trivial,by change r 12 ≤ r 5; omega⟩
    have ht : m (32*A.length+j) = f j := hm j (by omega)
    have hl := hf.small j hj
    rcases Nat.lt_trichotomy (j+f j) p with lt | eq | gt
    · rw [ite_eq_right (by omega)]
      refine ⟨r,Keep.self _ _,h12,(takeYes h1 (takeYes ?_ (takeNo ?_ .skip))).le (by decide)⟩
      all_goals unfold cap; msimp <;> omega
    · rw [ite_eq_left ⟨hj,eq⟩]
      refine ⟨put r 12 (j+1),(Keep.self _ _).edit _ _,by simp [put],
        takeYes h1 (takeYes ?_ (takeYes ?_ (assign ?_)))⟩
      all_goals unfold cap; msimp <;> omega
    · rw [ite_eq_right (by omega)]
      refine ⟨r,Keep.self _ _,h12,(takeYes h1 (takeNo ?_ .skip)).le (by decide)⟩
      unfold cap; msimp <;> omega
  · rw [ite_eq_right (by omega)]
    exact ⟨r,Keep.self _ _,h12,(takeNo (by msimp <;> omega) .skip).le (by decide)⟩

theorem logRank_spec {n p j} {r m : Tape} (hn : 0 < n) (hp : p ≤ 6*n)
    (h0 : r 0 = n) (h9 : r 9 = p) (h12 : r 12 = j) :
    Exec (cap n) logRank r m r (put m (rankBase n+p) j) 1 := by
  apply store
  unfold rankBase cap
  msimp <;> omega

end RangeMode.Concrete
