module

public import RangeMode.PackedSpan

@[expose] public section

namespace RangeMode.Packed.Plan
open Thin Fringe

def queryWith (z : Plan) (shelf : Shelf z) (n : Nat) (mem : Mem) (l r : Nat) : Work Nat :=
  let i := l/z.B+1
  let j := r/z.B
  if i ≤ j then Linear.finish n mem l (i*z.B) (j*z.B) r (z.interior shelf n mem i j)
  else Linear.finish n mem l l l r ⟨⟨0,0⟩,4⟩

theorem finish_spec {A : List Nat} {z : Plan} {shelf : Shelf z} {mem : Mem} {l u v r : Nat}
    (hm : Agrees (z.bodyWith shelf A.length) mem (z.buildWith shelf A))
    (hl : l < r) (hr : r ≤ A.length) (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r)
    (hu' : u-l ≤ z.B) (hv' : r-v ≤ z.B)
    {seed : Work Best} (ho : Opt A u v seed.val) (ht : seed.time ≤ 6000*z.B+1100) :
    let out := Linear.finish A.length mem l u v r seed
    Exact A l r out.val ∧ out.time ≤ 8000*z.B := by
  obtain ⟨hx,hc⟩ := expand_spec (Positions.read_correct (left_part hm)) hu huv hv hr ho
  have hb := z.bp
  exact ⟨hx.exact hl hr,by dsimp only [Linear.finish]; omega⟩

theorem queryWith_spec {A : List Nat} {z : Plan} {shelf : Shelf z} {mem : Mem} {l r : Nat}
    (hn : A.length < z.Q*z.B) (hm : Agrees (z.bodyWith shelf A.length) mem (z.buildWith shelf A))
    (hl : l < r) (hr : r ≤ A.length) :
    let out := z.queryWith shelf A.length mem l r
    Exact A l r out.val ∧ out.time ≤ 8000*z.B := by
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
  unfold queryWith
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
      (by omega) (by omega) (seed := ⟨⟨0,0⟩,4⟩) ho (by dsimp only; omega)

def query (z : Plan) := z.queryWith z.basic

theorem query_spec {A : List Nat} {z : Plan} {mem : Mem} {l r : Nat}
    (hn : A.length < z.Q*z.B) (hm : Agrees (z.body A.length) mem (z.build A))
    (hl : l < r) (hr : r ≤ A.length) :
    let out := z.query A.length mem l r
    Exact A l r out.val ∧ out.time ≤ 8000*z.B :=
  queryWith_spec (shelf := z.basic) hn hm hl hr

end RangeMode.Packed.Plan
