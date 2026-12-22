module

public import RangeMode.LadderImage

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

namespace Index

theorem interior_spec {q : Index} {A : List Nat} {m : Mem} {i j : Nat}
    (hn : A.length < q.Q*q.B) (hm : Agrees (q.body A.length) m (q.write A))
    (hij : i ≤ j) (hj : j < q.Q) (hr : j*q.B ≤ A.length) :
    let v := q.interior A.length m i j
    Opt A (i*q.B) (j*q.B) v.val ∧ v.time ≤ q.cost := by
  obtain ⟨ht,hf,hx⟩ := big_ok hn hm hij hj
  simp only [interior,cost]; split
  · have hs := Nat.le_trans hf (mass_top ..)
    refine ⟨⟨hf,?_⟩,by dsimp only [Work.charge]; omega⟩
    dsimp only [Work.charge]
    unfold high at *; omega
  · have hd : high A q.B i j ≤ q.z.F := by omega
    rw [q.sameF] at hd
    obtain ⟨ho,hy⟩ := Series.answer_ok hn (Positions.read_correct (left_part hm))
      (right_part (right_part (right_part hm))) hij hj hr hd
    exact ⟨ho,by dsimp only [Work.charge]; omega⟩

def time (q : Index) := q.cost+3000*q.B+1000
theorem bp (q : Index) : 0 < q.B := q.s.p.bp

def query (z : Index) (n : Nat) (mem : Mem) (l r : Nat) : Work Nat :=
  let i := l/z.B+1
  let j := r/z.B
  if i ≤ j then Linear.finish n mem l (i*z.B) (j*z.B) r (z.interior n mem i j)
  else Linear.finish n mem l l l r ⟨⟨0,0⟩,4⟩

theorem finish_spec {A : List Nat} {z : Index} {mem : Mem} {l u v r : Nat}
    (hm : Agrees (z.body A.length) mem (z.write A))
    (hl : l < r) (hr : r ≤ A.length) (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r)
    (hu' : u-l ≤ z.B) (hv' : r-v ≤ z.B)
    {seed : Work Best} (ho : Opt A u v seed.val) (ht : seed.time ≤ z.cost) :
    let out := Linear.finish A.length mem l u v r seed
    Exact A l r out.val ∧ out.time ≤ z.time := by
  obtain ⟨hx,hc⟩ := expand_spec (Positions.read_correct (left_part hm)) hu huv hv hr ho
  have hb := z.bp
  exact ⟨hx.exact hl hr,by dsimp only [Linear.finish,time]; omega⟩

theorem query_spec {A : List Nat} {z : Index} {mem : Mem} {l r : Nat}
    (hn : A.length < z.Q*z.B) (hm : Agrees (z.body A.length) mem (z.write A))
    (hl : l < r) (hr : r ≤ A.length) :
    let out := z.query A.length mem l r
    Exact A l r out.val ∧ out.time ≤ z.time := by
  let i := l/z.B+1
  let j := r/z.B
  have hj : j < z.Q := (Nat.div_lt_iff_lt_mul z.bp).mpr (by omega)
  have hv : j*z.B ≤ r := Nat.div_mul_le_self _ _
  have hv' : r < j*z.B+z.B := by
    have hm' := Nat.mod_lt r z.bp
    have he := Nat.div_add_mod' r z.B
    dsimp [j]; omega
  have hu : l < i*z.B := by
    have hm' := Nat.mod_lt l z.bp
    have he := Nat.div_add_mod' l z.B
    dsimp [i]; rw [Nat.succ_mul]; omega
  have hu' : i*z.B ≤ l+z.B := by
    dsimp [i]; rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  unfold query
  dsimp only
  split
  · rename_i hij
    change i ≤ j at hij
    obtain ⟨ho,ht⟩ := interior_spec hn hm hij hj (Nat.le_trans hv hr)
    exact finish_spec hm hl hr (Nat.le_of_lt hu) (Nat.mul_le_mul_right _ hij) hv
      (by omega) (by omega) ho ht
  · have hji : j ≤ l/z.B := by dsimp [j]; omega
    have hvj : j*z.B ≤ l := Nat.le_trans (Nat.mul_le_mul_right _ hji) (Nat.div_mul_le_self _ _)
    have ho : Opt A l l ⟨0,0⟩ := ⟨Nat.zero_le _,(empty_peak A (Nat.le_refl _)).symm⟩
    exact finish_spec hm hl hr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_lt hl)
      (by omega) (by omega) (seed := ⟨⟨0,0⟩,4⟩) ho (by dsimp only [cost]; omega)


end Index

end RangeMode.Ladder
