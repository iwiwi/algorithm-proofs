module

public import RangeMode.ConcreteBase

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def storeFields :=
  write (R 0 + R 11) (R 10) ;;ₘ
  write (K 2 * R 0 + R 10) (R 8 + K 1 - R 10) ;;ₘ
  write (K 3 * R 0 + R 11) (R 8 - R 10) ;;ₘ
  write (K 4 * R 0 + R 8) (R 11 + K 1)

def place :=
  (set 11 (idAt (R 8)) ;;ₘ set 12 (W (R 11))) ;;ₘ findBase ;;ₘ
    storeFields ;;ₘ set 9 (R 12) ;;ₘ set 8 (R 8 + K 1)

def labeling := set 8 (K 0) ;;ₘ loop (R 8) (R 0) place

theorem stored {n k i a} {r m : Tape} (h0 : r 0 = n) (h8 : r 8 = k) (h10 : r 10 = a)
    (h11 : r 11 = i) (hk : k < n) (hi : i < n) (ha : a ≤ k) :
    Exec (cap n) storeFields r m r (scatter m n k i a) 4 := by
  refine Exec.seq (store (i := n+i) (z := a) ?_)
    (.seq (store (i := 2*n+a) (z := k+1-a) ?_)
    (.seq (store (i := 3*n+i) (z := k-a) ?_) (store (i := 4*n+k) (z := i+1) ?_)))
  all_goals unfold cap; msimp <;> omega

theorem place_spec {A xs m k} (s : Stage A xs m k) (hk : k < xs.length) {r : Tape}
    (hr : Previous A xs k r) (h0 : r 0 = A.length) (h8 : r 8 = k) :
    ∃ u v, Keep 8 r u ∧ u 8 = k+1 ∧ Previous A xs (k+1) u ∧ Stage A xs v (k+1) ∧
      Exec (cap A.length) place r m u v 11 := by
  let i := xs[k]
  let x := Positions.key A i
  have h := s.toSorted
  have hn : k < A.length := by rw [← h.len]; exact hk
  have hi : i < A.length := h.bound (List.getElem_mem hk)
  have hh : m (48*A.length+k) = i := h.map k hk
  have hx : m i = x := h.raw i hi
  let a := put (put r 11 i) 12 x
  have ka : Keep 11 r a := ((Keep.self r 11).edit 11 _).edit 12 _
  have ha : Previous A xs k a :=
    fun j hj e => ⟨(ka.eq 9).trans (hr j hj e).1,(ka.eq 10).trans (hr j hj e).2⟩
  have h11 : a 11 = i := by simp [a,put]
  have h12 : a 12 = x := by simp [a,put]
  have ea : Exec (cap A.length) (set 11 (idAt (R 8)) ;;ₘ set 12 (W (R 11))) r m a m 2 := by
    unfold idAt
    refine Exec.seq (assign (z := i) ?_) (assign (z := x) ?_)
    all_goals unfold cap; msimp <;> omega
  obtain ⟨b,kb,hb,e11,e12,eb⟩ := findBase_spec h hk ha ((ka.eq 8).trans h8) h12
  have kr := (ka.short (by decide : 9 ≤ 11)).chain kb
  have h8' := (kr.eq 8).trans h8
  have e := stored (m := m) ((kr.eq 0).trans h0) h8' hb (e11.trans h11)
    hn hi (h.key_range hk).1
  let u := put (put b 9 x) 8 (k+1)
  have kp : Keep 8 r u := ((kr.short (by decide : 8 ≤ 9)).edit 9 _).edit 8 _
  have hu : Previous A xs (k+1) u := by
    intro j hj he
    have : j = k := by omega
    subst j
    exact ⟨by simp [u,put,x,i],hb⟩
  refine ⟨u,_,kp,by simp [u,put],hu,s.step hk,ea.seq (eb.seq (e.seq
    (.seq (assign (e := R 12) (z := x) ⟨trivial,e12.trans h12⟩) (assign ?_))))⟩
  unfold cap; msimp <;> omega

end RangeMode.Concrete
