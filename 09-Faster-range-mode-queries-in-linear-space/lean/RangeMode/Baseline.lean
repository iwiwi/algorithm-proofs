module

public import RangeMode.ScanBuild

@[expose] public section

/-! A finite checked version of the linear-space benchmark. The word
charges, storage layout and preprocessing loops are described in the
report. No bound in this file counts the cost of evaluating a Lean term
as the cost of executing the corresponding array algorithm. -/
namespace RangeMode.Linear

/-- The terms cover sorting, scatter, the heavy table, then 2^g row
    sweeps including resets, virtual padding, and unary emission. -/
def prepare (n g b L : Nat) :=
  512*((L+1)*n + n + 2^b*2^g + 2^g*(n+2^L+4*2^g+L+4))

def scratch (n g b L : Nat) := 64*(1+n+2^g+2^b+L)

theorem Scale.small {n g b L : Nat} (h : Scale n g b L) :
    2^g ≤ 2*n ∧ 2^b ≤ 2*n ∧ L ≤ 2*n := by
  have ht := h.split
  exact ⟨Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h.high,
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h.high,
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) h.high⟩

theorem Scale.scratch_bound {n g b L : Nat} (h : Scale n g b L) :
    scratch n g b L ≤ 512*n := by
  have hp := h.hn
  have ht := h.small
  unfold scratch
  omega

theorem Scale.prep {n g b L : Nat} (h : Scale n g b L) :
    prepare n g b L ≤ 12000*(n*2^g) := by
  have hn := h.hn
  obtain ⟨hg,_,hl⟩ := h.small
  have ht := h.high
  have hr := h.wide
  have he := h.product
  have hs := Nat.le_mul_of_pos_right n (Nat.pow_pos (by decide : 0 < 2) (n := g))
  have h1 := Nat.mul_le_mul_right n (show L+1 ≤ 2*2^g+1 by omega)
  rw [Nat.add_mul (2*2^g), Nat.one_mul,Nat.mul_assoc,Nat.mul_comm (2^g) n] at h1
  have h2 := Nat.mul_le_mul_left (2^g) (show n+2^L+4*2^g+L+4 ≤ 17*n by omega)
  rw [Nat.mul_left_comm,Nat.mul_comm (2^g) n] at h2
  unfold prepare
  omega

theorem Scale.capacity {n g b L : Nat} (h : Scale n g b L) :
    words n g b L + scratch n g b L + 8*2^L < 2^(20*L) := by
  have ht := h.space
  have hw := h.scratch_bound
  have hn := h.low
  have hl := h.hl
  have hh : 1024*2^L ≤ 2^(20*L) := by
    rw [show 1024 = 2^10 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- All n>0, arbitrary full-width Nat keys, worst case over queries.
    The header includes n,g,b,L as well as the strides and 32 is an
    upper bound on its size. The image excludes those header words. -/
theorem benchmark {A : List Nat} (hn : 0 < A.length)
    (keys : ∀ x ∈ A, x < 2^(20*(A.length.log2+1))) :
    let n := A.length
    let L := n.log2+1
    let g := grid L
    let b := L-g
    let img := image A g b L
    let M := 2^(20*L)
    words n g b L ≤ 53*n ∧ scratch n g b L ≤ 512*n ∧
    words n g b L + scratch n g b L + 8*2^L < M ∧
    prepare n g b L ≤ 12000*(n*2^g) ∧ (2^g)^2 ≤ 2*n*L ∧
    (time g b L)^2*L ≤ (8*22000^2)*n ∧
    (∀ i, img i < M) ∧ (∀ i, body n g b L ≤ i → img i = 0) ∧
    ∀ l r, l < r → r ≤ n →
      let out := query n g b L (access img) l r
      Exact A l r out.val ∧ out.time ≤ time g b L := by
  let L := A.length.log2+1
  let g := grid L
  let b := L-g
  have h : Scale A.length g b L := choose_scale hn
  have hh := h.capacity
  have ht := h.low
  have hp := h.product
  obtain ⟨hi,hz,hm⟩ := h.image_spec (show 2^L+1 < 2^(20*L) by omega) keys
  exact ⟨h.space,h.scratch_bound,hh,h.prep,h.root.2,h.rate,hi,hz,
    fun _ _ hl hr => query_spec (by rw [hp]; exact ht) h.hl hm hl hr⟩

end RangeMode.Linear
