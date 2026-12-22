module

public import RangeMode.Tile

@[expose] public section

/-! The mixed-radix permutation is computed at access time.
Outer and contraction digits come off the low end, lane digits
come off the high end. -/
namespace RangeMode.Bulk.Tile
open Tensor Thin Digits Packet

def physical (t : Tile) (Z : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, i, b, _ => (i,b)
  | k+1, i, b, j =>
    let N := (t.R*t.D*Z)^k
    let c := j/N
    let v := t.physical Z k i (pair Z b (c%Z)) (j%N)
    (pair t.R v.1 (c/Z/t.D), pair t.D v.2 (c/Z%t.D))

def rawInput (t : Tile) (Z k : Nat) (X : Matrix) (i b : Nat) : VectorI :=
  fun j => let v := t.physical Z k i b j; X v.1 v.2

theorem physical_bounds (t : Tile) {Z k i b j q C : Nat} (hp : 0 < Z) (hi : i < q)
    (hb : b < C) (hj : j < (t.R*t.D*Z)^k) :
    let v := t.physical Z k i b j
    v.1 < q*t.R^k ∧ v.2 < C*Z^k*t.D^k := by
  induction k generalizing C b j with
  | zero => simpa [physical] using And.intro hi hb
  | succ k ih =>
    let N := (t.R*t.D*Z)^k
    have hn : 0 < N := Nat.pow_pos (Nat.mul_pos (Nat.mul_pos t.hr t.hd) hp)
    rw [Nat.pow_succ'] at hj
    have hc : j/N/Z < t.R*t.D := (Nat.div_lt_iff_lt_mul hp).mpr
      ((Nat.div_lt_iff_lt_mul hn).mpr hj)
    have hrow := (Nat.div_lt_iff_lt_mul t.hd).mpr hc
    obtain ⟨ho,ha⟩ := ih (pair_lt hb (Nat.mod_lt (j/N) hp)) (Nat.mod_lt j hn)
    simp only [physical]
    rw [Nat.pow_succ t.R,Nat.pow_succ t.D,Nat.pow_succ',
      ← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc C Z]
    exact ⟨pair_lt ho hrow,pair_lt ha (Nat.mod_lt _ t.hd)⟩

theorem low_digits (t : Tile) {Z k i b row d a j : Nat} (hd : d < t.D) (ha : a < Z)
    (hj : j < (t.R*t.D*Z)^k) :
    let v := t.physical Z k i (pair Z b a) j
    t.physical Z (k+1) i b (pair ((t.R*t.D*Z)^k) (pair Z (pair t.D row d) a) j)
      = (pair t.R v.1 row, pair t.D v.2 d) := by
  simp only [physical,pair_snd hj,pair_fst hj,pair_snd ha,pair_fst ha,pair_snd hd,pair_fst hd]

def paths (t : Tile) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, c => (c%t.M) :: t.paths k (c/t.M)

theorem path_len (t : Tile) (k c : Nat) : (t.paths k c).length = k := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => simp [paths,ih]

theorem path_labels (t : Tile) {r : Nat} (hr : 0 < r) (k c : Nat) :
    (t.base r hr).labels (t.paths k c) := by
  induction k generalizing c with
  | zero => simp [Base.labels,paths]
  | succ k ih =>
    intro u hu
    rw [paths,List.mem_cons] at hu
    rcases hu with rfl | h
    · change c%t.M ≤ t.M-1
      have := Nat.mod_lt c t.hm
      omega
    · exact ih _ u h

theorem apply_digit (t : Tile) {r : Nat} (hr : 0 < r) (k : Nat) {u a : Nat}
    (hu : u < t.M) (X : Matrix) (i b : Nat) (ha : a < (t.base r hr).Z) :
    let L := t.base r hr
    let x := t.rawInput L.Z (k+1) X i b
    Agrees (L.raw^k)
      (fun j => (L.target u).op (fun l => x (pair (L.raw^k) l j)) a)
      (t.rawInput L.Z k (t.step u X) i (pair L.Z b a)) := by
  intro L x j hj
  let v := t.physical L.Z k i (pair L.Z b a) j
  change t.f u (fun row d => x (pair (L.raw^k) (pair L.Z (pair t.D row d) a) j))
    = t.f u (window X t.R t.D v.1 v.2)
  apply (t.linear u hu).ext
  intro row _ d hd
  have he := t.low_digits (Z := L.Z) (i := i) (b := b) (row := row) hd ha (k := k) hj
  dsimp only [x,rawInput]
  rw [show L.raw = t.R*t.D*L.Z from rfl,he]
  rfl

theorem striped (t : Tile) {r : Nat} (hr : 0 < r) (k c : Nat) (X : Matrix) (i b : Nat)
    {z : Nat} (hz : z < (t.base r hr).Z^k) :
    let L := t.base r hr
    run ((t.paths k c).map L.target) (t.rawInput L.Z k X i b) z =
      t.chain k c X i (pair (L.Z^k) b z) := by
  intro L
  induction k generalizing c X b z with
  | zero =>
    have he : z = 0 := by rw [Nat.pow_zero] at hz; omega
    subst z
    simp [paths,run,chain,pair,rawInput,physical]
  | succ k ih =>
    let a := z / L.Z^k
    let j := z % L.Z^k
    have hp : 0 < L.Z^k := Nat.pow_pos L.Z_pos
    have ha : a < L.Z := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.pow_succ'] at hz; exact hz)
    have hj : j < L.Z^k := Nat.mod_lt _ hp
    have ez : z = pair (L.Z^k) a j := (Rule.pair_eta _ _).symm
    have hu := Nat.mod_lt c t.hm
    have hl : c%t.M ≤ L.m := by change c%t.M ≤ t.M-1; omega
    have hg := Base.targets_good (t.path_labels hr k (c/t.M))
    obtain ⟨hs,hd⟩ := L.target_dims (t.paths k (c/t.M))
    rw [path_len] at hs hd
    rw [ez,paths,List.map_cons,Base.push_uniform (Base.target_ok hl) hg hs hd ha hj]
    have he := t.apply_digit hr k hu X i b ha
    have hrun := run_congr hg (fun j h => he j (by rw [hs] at h; exact h))
    change Good ((t.paths k (c/t.M)).map L.target) at hg
    rw [hd] at hrun
    rw [hrun j hj,ih _ _ _ hj,chain,Nat.pow_succ',pair_cascade]

end RangeMode.Bulk.Tile
