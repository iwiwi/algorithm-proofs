module

public import RangeMode.ConcreteStage

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def Previous (A xs : List Nat) (k : Nat) (r : Tape) :=
  ∀ j (hj : j < xs.length), j+1 = k →
    r 9 = Positions.key A xs[j] ∧ r 10 = Positions.base A (Positions.key A xs[j])

def findBase :=
  cond (R 8) (K 0) (set 10 (R 8))
    (cond (R 12) (R 9) skip (set 10 (R 8)))

theorem findBase_spec {A xs m} (h : Sorted A xs m) {r : Tape} {k} (hk : k < xs.length)
    (hp : Previous A xs k r) (h8 : r 8 = k)
    (h12 : r 12 = Positions.key A xs[k]) :
    ∃ a, Keep 9 r a ∧ a 10 = Positions.base A (Positions.key A xs[k]) ∧
      a 11 = r 11 ∧ a 12 = r 12 ∧ Exec (cap A.length) findBase r m a m 3 := by
  have hn := h.len
  have ht : 0 < cap A.length := by unfold cap; omega
  obtain ⟨hl,hr⟩ := h.key_range hk
  cases k with
  | zero =>
    refine ⟨put r 10 0,(Keep.self _ _).edit _ _,by simp [put]; omega,rfl,rfl,
      (takeYes (x := R 8) (y := K 0) (r := r) (M := cap A.length) ⟨trivial,ht,by change r 8 ≤ 0; omega⟩
        (assign (e := R 8) (z := 0) ⟨trivial,h8⟩)).le (by decide)⟩
  | succ j =>
    have hj : j < xs.length := by omega
    obtain ⟨h9,h10⟩ := hp j hj rfl
    have he := List.pairwise_iff_getElem.mp h.lt j (j+1) hj hk (by omega)
    have hy : LTtest (cap A.length) r m (K 0) (R 8) :=
      ⟨ht,trivial,by change 0 < r 8; omega⟩
    rcases he with he | ⟨he,_⟩
    · have hb := Positions.ordered A he
      have hh := (h.key_range hj).2
      have hy' : LTtest (cap A.length) r m (R 9) (R 12) :=
        ⟨trivial,trivial,by change r 9 < r 12; omega⟩
      exact ⟨put r 10 (j+1),(Keep.self _ _).edit _ _,by simp [put]; omega,rfl,rfl,
        takeNo hy (takeNo hy' (assign (e := R 8) (z := j+1) ⟨trivial,h8⟩))⟩
    · rw [he] at h10
      have hy' : LEtest (cap A.length) r m (R 12) (R 9) :=
        ⟨trivial,trivial,by change r 12 ≤ r 9; omega⟩
      exact ⟨r,Keep.self _ _,h10,rfl,rfl,(takeNo hy (takeYes hy' .skip)).le (by decide)⟩

end RangeMode.Concrete
