module

public import RangeMode.Interior

@[expose] public section

/-! A finite contiguous index for the linear-space benchmark.
The query sees n and its parameter header, one persistent array,
and just the supplied endpoints. All block sizes are powers of two. -/
namespace RangeMode.Linear
open Thin Digits Fringe Interior

def prefixTable (A : List Nat) (g b : Nat) : Mem :=
  pack (2^g) (fun k j => (A.take (j*2^b)).count (palette A g k))

def rowsTable (A : List Nat) (g b w : Nat) : Mem :=
  pack (Unary.slots (2^g) w) (fun i => Unary.write (2^g) w (raw A g b i))

def body (n g b w : Nat) :=
  Positions.words n + (2^b + (2^b*2^g + 2^g * Unary.slots (2^g) w))

def words (n g b w : Nat) := 32 + body n g b w

def build (A : List Nat) (g b w : Nat) : Mem :=
  append (Positions.words A.length) (Positions.write A)
    (append (2^b) (fun k => palette A g k)
      (append (2^b*2^g) (prefixTable A g b) (rowsTable A g b w)))

def spanAt (n g b w : Nat) (mem : Mem) (i j : Nat) : Work Best :=
  let keys := view mem (Positions.words n)
  let pre := view keys (2^b)
  let rows := view pre (2^b*2^g)
  let P : Prefixes := fun k p => (pre (pair (2^g) k p)).toNat
  span (Positions.read n mem) (fun k => (keys k).toNat) P
    (view rows (i*Unary.slots (2^g) w)) n g b w i j

theorem spanAt_spec {A : List Nat} {mem : Mem} {g b w i j : Nat}
    (hn : A.length < 2^b*2^g) (hw : 0 < w)
    (hm : Agrees (body A.length g b w) mem (build A g b w))
    (hij : i ≤ j) (hj : j < 2^g) (hr : j*2^b ≤ A.length) :
    let z := spanAt A.length g b w mem i j
    Opt A (i*2^b) (j*2^b) z.val ∧ z.time ≤ spanTime g b w := by
  let keys := view mem (Positions.words A.length)
  let pre := view keys (2^b)
  let rows := view pre (2^b*2^g)
  let K : Keys := fun k => (keys k).toNat
  let P : Prefixes := fun k p => (pre (pair (2^g) k p)).toNat
  have hk : Agrees (2^b) keys (fun k => palette A g k) := left_part (right_part hm)
  have hp : Agrees (2^b*2^g) pre (prefixTable A g b) :=
    left_part (right_part (right_part hm))
  have hrow : Agrees (2^g*Unary.slots (2^g) w) rows (rowsTable A g b w) :=
    right_part (right_part (right_part hm))
  have he : ∀ k < 2^b, K k = palette A g k := by
    intro k h
    simp [K,hk k h]
  have hc : Covers A K g b := by
    intro x hx
    obtain ⟨k,h,e⟩ := palette_covers hn x hx
    exact ⟨k,h,by rw [he k h,e]⟩
  have hP : ∀ k < 2^b, score P i j k = freq A (i*2^b) (j*2^b) (K k) := by
    intro k h
    have hi : i < 2^g := by omega
    have h1 := hp _ (pair_lt h hi)
    have h2 := hp _ (pair_lt h hj)
    simp only [prefixTable,pack,pair_fst hi,pair_snd hi] at h1
    simp only [prefixTable,pack,pair_fst hj,pair_snd hj] at h2
    simp only [score,P,h1,h2,Int.toNat_natCast,he k h]
    exact score_count (palette A g) (Nat.mul_le_mul_right _ hij) k
  exact span_spec (Positions.read_correct (left_part hm)) hc hP
    (pack_at hrow (Nat.lt_of_le_of_lt hij hj)) hw (Nat.le_of_lt hj) hr

def finish (n : Nat) (mem : Mem) (l u v r : Nat) (seed : Work Best) : Work Nat :=
  let ans := expand (Positions.read n mem) n l u v r seed.val
  ⟨ans.val.key,128+seed.time+ans.time⟩

def query (n g b w : Nat) (mem : Mem) (l r : Nat) : Work Nat :=
  let i := l/2^b+1
  let j := r/2^b
  if i ≤ j then finish n mem l (i*2^b) (j*2^b) r (spanAt n g b w mem i j)
  else finish n mem l l l r ⟨⟨0,0⟩,4⟩

def time (g b w : Nat) := 148 + spanTime g b w + 296*2^b

theorem finish_spec {A : List Nat} {mem : Mem} {l u v r g b w : Nat}
    (hm : Agrees (body A.length g b w) mem (build A g b w))
    (hl : l < r) (hr : r ≤ A.length) (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r)
    (hu' : u-l ≤ 2^b) (hv' : r-v ≤ 2^b)
    {seed : Work Best} (ho : Opt A u v seed.val) (ht : seed.time ≤ spanTime g b w) :
    let out := finish A.length mem l u v r seed
    Exact A l r out.val ∧ out.time ≤ time g b w := by
  obtain ⟨hx,hc⟩ := expand_spec (Positions.read_correct (left_part hm)) hu huv hv hr ho
  exact ⟨hx.exact hl hr,by dsimp [finish,time]; omega⟩

theorem query_spec {A : List Nat} {mem : Mem} {l r g b w : Nat}
    (hn : A.length < 2^b*2^g) (hw : 0 < w)
    (hm : Agrees (body A.length g b w) mem (build A g b w))
    (hl : l < r) (hr : r ≤ A.length) :
    let out := query A.length g b w mem l r
    Exact A l r out.val ∧ out.time ≤ time g b w := by
  let i := l/2^b+1
  let j := r/2^b
  have hb : 0 < 2^b := Nat.pow_pos (by decide)
  have hj : j < 2^g := (Nat.div_lt_iff_lt_mul hb).mpr (by
    rw [Nat.mul_comm]; omega)
  have hv : j*2^b ≤ r := Nat.div_mul_le_self _ _
  have hv' : r < j*2^b + 2^b := by
    have hm' := Nat.mod_lt r hb
    have he := Nat.mod_add_div r (2^b)
    dsimp [j]; rw [Nat.mul_comm]; omega
  have hu : l < i*2^b := by
    have hm' := Nat.mod_lt l hb
    have he := Nat.mod_add_div l (2^b)
    dsimp [i]; rw [Nat.succ_mul,Nat.mul_comm]; omega
  have hu' : i*2^b ≤ l+2^b := by
    dsimp [i]; rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  unfold query
  dsimp only
  split
  · rename_i hij
    change i ≤ j at hij
    obtain ⟨ho,ht⟩ := spanAt_spec hn hw hm hij hj (Nat.le_trans hv hr)
    exact finish_spec hm hl hr (Nat.le_of_lt hu) (Nat.mul_le_mul_right _ hij) hv
      (by omega) (by omega) ho ht
  · rename_i hij
    have hji : j ≤ l/2^b := by dsimp [j]; omega
    have hvj : j*2^b ≤ l := Nat.le_trans (Nat.mul_le_mul_right _ hji) (Nat.div_mul_le_self _ _)
    have ho : Opt A l l ⟨0,0⟩ := ⟨Nat.zero_le _,(empty_peak A (Nat.le_refl _)).symm⟩
    exact finish_spec hm hl hr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_lt hl)
      (by omega) (by omega) (seed := ⟨⟨0,0⟩,4⟩) ho (by dsimp [spanTime]; omega)

end RangeMode.Linear
