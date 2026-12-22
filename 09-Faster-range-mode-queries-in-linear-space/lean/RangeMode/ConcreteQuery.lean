module

public import RangeMode.ConcreteSpan

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def splitGrid := set 8 (R 1 / R 6 + K 1) ;;ₘ set 9 (R 2 / R 6)

def full := (set 10 (R 8 * R 6) ;;ₘ set 11 (R 9 * R 6)) ;;ₘ span

def empty :=
  set 10 (R 1) ;;ₘ set 11 (R 1) ;;ₘ set 12 (K 0) ;;ₘ set 13 (K 0)

def solve := splitGrid ;;ₘ cond (R 8) (R 9) full empty ;;ₘ finish

theorem solve_spec {A : List Nat} {m : Tape} {g b L}
    (h : Linear.Scale A.length g b L) (hm : Index A g b L m)
    {l z : Nat} (hl : l < z) (hz : z ≤ A.length)
    {r : Tape} (ha : Params A.length g b L r) (h1 : r 1 = l) (h2 : r 2 = z) :
    ∃ u, Exact A l z (u 0) ∧ Exec (cap A.length) solve r m u m (Linear.time g b L) := by
  let i := l/2^b+1
  let j := z/2^b
  have hn := h.hn
  have hb : 0 < 2^b := Nat.pow_pos (by decide)
  have h6 := ha.2.2.2.1
  have hg := h.small
  have hj : j < 2^g := (Nat.div_lt_iff_lt_mul hb).mpr (by
    rw [Nat.mul_comm,h.product]
    exact Nat.lt_of_le_of_lt hz h.low)
  have hv : j*2^b ≤ z := Nat.div_mul_le_self _ _
  have hv' : z < j*2^b + 2^b := by
    have ht := Nat.mod_lt z hb
    have he := Nat.mod_add_div z (2^b)
    dsimp [j]; rw [Nat.mul_comm]; omega
  have hu : l < i*2^b := by
    have ht := Nat.mod_lt l hb
    have he := Nat.mod_add_div l (2^b)
    dsimp [i]; rw [Nat.succ_mul,Nat.mul_comm]; omega
  have hu' : i*2^b ≤ l+2^b := by
    dsimp [i]; rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  let v := put (put r 8 i) 9 j
  have kv : Keep 8 r v := ((Keep.self r _).edit 8 _).edit 9 _
  have ev : Exec (cap A.length) splitGrid r m v m 2 := by
    have ht := Nat.div_le_self l (2^b)
    refine .seq (assign (z := i) ?_) (assign (z := j) ?_)
    all_goals unfold cap; msimp <;> omega
  have h8 : v 8 = i := by simp [v,put]
  have h9 : v 9 = j := by simp [v,put]
  have h6' := (kv.eq 6).trans h6
  by_cases hle : i ≤ j
  · let a := put (put v 10 (i*2^b)) 11 (j*2^b)
    have ka : Keep 10 v a := ((Keep.self v _).edit 10 _).edit 11 _
    have ht : LEtest (cap A.length) v m (R 8) (R 9) :=
      ⟨trivial,trivial,by change v 8 ≤ v 9; omega⟩
    have heu : i*2^b ≤ j*2^b := Nat.mul_le_mul_right _ hle
    have ea : Exec (cap A.length) (set 10 (R 8 * R 6) ;;ₘ set 11 (R 9 * R 6)) v m a m 2 := by
      refine .seq (assign (z := i*2^b) ?_) (assign (z := j*2^b) ?_)
      all_goals unfold cap; msimp <;> omega
    have sa : Aligned A.length g b L i j a :=
      ⟨ha.keep (kv.chain ka),h8,h9,by simp [a,put],by simp [a,put]⟩
    obtain ⟨y,w,ky,sy,oy,ey⟩ := span_spec h hm hle hj (by omega) sa
    have kr := (kv.chain ka).chain ky
    obtain ⟨u,ou,eu⟩ := finish_spec hm.pos (Nat.le_of_lt hu) heu hv hz hl
      ((kr.eq 0).trans ha.1) ((kr.eq 1).trans h1) ((kr.eq 2).trans h2)
      ((ky.eq 10).trans sa.start) ((ky.eq 11).trans sa.stop) sy oy
    exact ⟨u,ou,(ev.seq ((takeYes ht (ea.seq ey)).seq eu)).le (by unfold Linear.time; omega)⟩
  · have ht : LTtest (cap A.length) v m (R 9) (R 8) :=
      ⟨trivial,trivial,by change v 9 < v 8; omega⟩
    have hji : j ≤ l/2^b := by dsimp [i] at hle; omega
    have hvj : j*2^b ≤ l := Nat.le_trans (Nat.mul_le_mul_right _ hji) (Nat.div_mul_le_self _ _)
    let a := put (put (put (put v 10 l) 11 l) 12 0) 13 0
    have h1' := (kv.eq 1).trans h1
    have ea : Exec (cap A.length) empty v m a m 4 := by
      refine .seq (assign (z := l) ?_) (.seq (assign (z := l) ?_)
        (.seq (assign (z := 0) ?_) (assign (z := 0) ?_)))
      all_goals unfold cap; msimp <;> omega
    have ho : Opt A l l ⟨0,0⟩ := ⟨Nat.zero_le _,(empty_peak A (Nat.le_refl _)).symm⟩
    obtain ⟨u,ou,eu⟩ := finish_spec (r := a) hm.pos (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_of_lt hl) hz hl ha.1 h1 h2 (by simp [a,put]) (by simp [a,put])
      (by simp [Holds,a,put]) ho
    exact ⟨u,ou,(ev.seq ((takeNo ht ea).seq eu)).le (by unfold Linear.time; omega)⟩

end RangeMode.Concrete
