module

public import RangeMode.ConcreteTape

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

theorem probe_bit {A : List Nat} {r m : Tape} {i d x}
    (h : Raw A m) (hn : r 0 = A.length) (hd : r 8 = d) (hi : r 10 = i)
    (hx : m (baseIn A.length+i) = x) (hb : i < A.length) (hv : x < A.length)
    {lo : Bool} {u v t}
    (he : Exec (cap A.length) (if part A d lo x then emit else skip) r m u v t) :
    Exec (cap A.length) (filterOne lo) r m u v (1+t) := by
  have hr := h _ hv
  have hp := Nat.mod_lt (Positions.key A x / 2^d) (by decide : 0 < 2)
  unfold baseIn at hx
  unfold filterOne idAt
  unfold cap at he ⊢
  by_cases hf : Positions.key A x / 2^d % 2 ≤ 0
  · apply takeYes (by msimp <;> omega)
    simpa [part,zeroBit,low,hf] using he
  · apply takeNo (by msimp <;> omega)
    cases lo <;> simpa [part,zeroBit,low,hf] using he

def grown (A : List Nat) (d : Nat) (lo : Bool) (ys : List Nat) (x : Nat) :=
  if part A d lo x then ys++[x] else ys

theorem filter_spec {A : List Nat} {r m : Tape} {i d x ys}
    (h : Raw A m) (hn : r 0 = A.length) (hd : r 8 = d) (hi : r 10 = i)
    (hx : m (baseIn A.length+i) = x) (hb : i < A.length) (hv : x < A.length)
    (hk : r 9 = ys.length) (hy : Seg (baseOut A.length) ys m) (hl : ys.length ≤ 2*A.length)
    (lo : Bool) :
    ∃ u v, Keep 9 r u ∧ Keep (baseOut A.length) m v ∧ u 10 = i ∧
      u 9 = (grown A d lo ys x).length ∧ Seg (baseOut A.length) (grown A d lo ys x) v ∧
      Exec (cap A.length) (filterOne lo) r m u v 3 := by
  by_cases he : part A d lo x = true
  · have ep := emit_spec hn hi hx hb (by omega)
    rw [hk] at ep
    rw [grown,ite_eq_left he]
    refine ⟨put r 9 (ys.length+1),put m (baseOut A.length+ys.length) x,
      (Keep.self _ _).edit 9 _,(Keep.self _ _).edit _ _ (by omega),hi,
      by simp [put],hy.snoc x,?_⟩
    apply probe_bit h hn hd hi hx hb hv (t := 2)
    rw [ite_eq_left he]
    exact ep
  · rw [grown,ite_eq_right he]
    refine ⟨r,m,Keep.self _ _,Keep.self _ _,hi,hk,hy,?_⟩
    apply probe_bit h hn hd hi hx hb hv (t := 2)
    rw [ite_eq_right he]
    exact Exec.skip.le (by decide)

end RangeMode.Concrete
