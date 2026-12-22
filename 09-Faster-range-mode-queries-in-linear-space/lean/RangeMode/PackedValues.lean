module

public import RangeMode.PackedHigh

@[expose] public section

/-! Connecting the constrained prefix matrix to real keys, with
unused coordinates padded by zeros. -/
namespace RangeMode.Packed
open Probe Thin Fringe

def entry (xs A : List Nat) (k : Nat) :=
  match xs[k]? with
  | none => 0
  | some x => A.count x

theorem entries {xs : List Nat} (A : List Nat) {d : Nat} (hd : xs.length ≤ d) :
    total d (entry xs A) = mass A xs := by
  induction xs generalizing d with
  | nil =>
    have he : entry [] A = fun _ => 0 := by funext k; simp [entry]
    simp [he,total_const,mass]
  | cons x xs ih =>
    cases d with
    | zero => simp at hd
    | succ d =>
      rw [Nat.add_comm d,Mix.total_plus]
      have he : (fun i => entry (x::xs) A (1+i)) = entry xs A := by
        funext i; simp [entry,Nat.add_comm 1 i]
      rw [he,ih (by simpa using hd)]
      simp [total,mass,entry]

theorem entry_diff (xs A : List Nat) (k : Nat) {l r : Nat} (hl : l ≤ r) :
    entry xs (A.take r) k =
      entry xs (A.take l) k + entry xs (slice A l r) k := by
  unfold entry
  cases xs[k]? with
  | none => rfl
  | some x => exact Positions.count_diff _ _ hl

namespace Plan

def coords (z : Plan) (A : List Nat) := heavy A z.F A
def keyAt (z : Plan) (A : List Nat) : Keys := fun k => (z.coords A)[k]?.getD 0
def matrix (z : Plan) (A : List Nat) : Prefixes :=
  fun k i => entry (z.coords A) (A.take (i*z.B)) k

theorem length_coords {z : Plan} {A : List Nat} (hn : A.length < z.Q*z.B) :
    (z.coords A).length < z.D :=
  Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (heavy_size A z.F) (z.cover ▸ hn))

theorem actual_score {z : Plan} {A : List Nat} {i j : Nat} (hij : i ≤ j) (k : Nat) :
    score (z.matrix A) i j k = entry (z.coords A) (slice A (i*z.B) (j*z.B)) k := by
  rw [score,matrix,matrix,entry_diff _ A _ (Nat.mul_le_mul_right z.B hij),Nat.add_sub_cancel_left]

theorem counts_actual {z : Plan} {A : List Nat} (hn : A.length < z.Q*z.B) :
    z.Counts (z.matrix A) := by
  have hn1 := Nat.lt_of_lt_of_le hn z.sq_le
  have hs := Nat.le_of_lt (length_coords hn)
  have hm : ∀ xs : List Nat, total z.D (entry (z.coords A) xs) ≤ xs.length := by
    intro xs
    rw [entries xs hs]
    exact mass_upper _ _ (heavy_spec A z.F A).1
  constructor
  · intro k _ i j hij
    unfold matrix
    rw [entry_diff _ A _ (Nat.mul_le_mul_right z.B hij)]
    omega
  · intro k hk i
    apply Nat.le_trans (one_term hk (entry (z.coords A) (A.take (i*z.B))))
    apply Nat.le_trans (hm _)
    rw [List.length_take]; omega
  · intro i j hij
    apply Nat.le_trans _ (Nat.le_trans (hm (slice A (i*z.B) (j*z.B))) (by
      rw [slice,List.length_take,Nat.sub_mul]; omega))
    exact total_le fun k _ => Nat.le_of_eq (actual_score hij k)
  · apply Nat.le_trans (hm (A.take (z.Q*z.B)))
    rw [List.length_take]; omega

theorem cap_high {z : Plan} {A : List Nat} (hn : A.length < z.Q*z.B)
    {i j k : Nat} (hij : i ≤ j) (hk : z.Wins (z.matrix A) i j k) :
    let f := score (z.matrix A) i j k
    f ≤ freq A (i*z.B) (j*z.B) (z.keyAt A k) ∧
      max (min z.F (peak A (i*z.B) (j*z.B))) f = peak A (i*z.B) (j*z.B) := by
  let f := score (z.matrix A) i j k
  have he : f ≤ freq A (i*z.B) (j*z.B) (z.keyAt A k) := by
    unfold f
    rw [actual_score hij]
    unfold entry keyAt
    cases (z.coords A)[k]? <;> simp [freq]
  have hu := Nat.le_trans he (upper _ _ _ _)
  refine ⟨he,?_⟩
  change max _ f = _
  by_cases h : z.F < peak A (i*z.B) (j*z.B)
  · let x := topKey A (i*z.B) (j*z.B)
    have hx : z.F < A.count x := Nat.lt_of_lt_of_le h (slice_count_bound _ _ x)
    have hx' : x ∈ A := List.count_pos_iff.mp (by omega)
    have hm : x ∈ z.coords A := ((heavy_spec A z.F A).2 x).mpr ⟨hx',hx⟩
    obtain ⟨j',hj',hv⟩ := List.mem_iff_getElem.mp hm
    have hw := hk.2 _ (Nat.lt_trans hj' (length_coords hn))
    rw [actual_score hij,entry,List.getElem?_eq_getElem hj',hv] at hw
    change peak A (i*z.B) (j*z.B) ≤ f at hw
    omega
  · omega

end Plan
end RangeMode.Packed
