module

public import RangeMode.Layout

@[expose] public section

/-! Monotone bounded rows. We store a mark at j + f j for each column j.
Each word is accompanied by the total number of preceding marks. No select
or popcount instruction or uncharged lookup table is required. -/
namespace RangeMode.Unary
open Thin

structure Row (s : Nat) (f : Nat → Nat) : Prop where
  mono : ∀ i j, i ≤ j → j ≤ s → f i ≤ f j
  small : ∀ i, i ≤ s → f i ≤ s

def rank (s : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | p+1 =>
    let j := rank s f p
    if j ≤ s ∧ j + f j = p then j+1 else j

theorem rank_step (s : Nat) (f : Nat → Nat) (p : Nat) :
    rank s f p ≤ rank s f (p+1) ∧ rank s f (p+1) ≤ rank s f p + 1 := by
  rw [rank]; dsimp only
  split <;> omega

theorem rank_bounds (s : Nat) (f : Nat → Nat) (p : Nat) :
    rank s f p ≤ p ∧ rank s f p ≤ s+1 := by
  induction p with
  | zero => simp [rank]
  | succ p ih =>
    rw [rank]; dsimp only
    split <;> omega

theorem rank_iff {s : Nat} {f : Nat → Nat} (hf : Row s f) {j : Nat} (hj : j ≤ s) (p : Nat) :
    j < rank s f p ↔ j + f j < p := by
  induction p generalizing j with
  | zero => simp [rank]
  | succ p ih =>
    have hjp := ih hj
    have hp := rank_step s f p
    constructor
    · intro ht
      by_cases h : j < rank s f p
      · omega
      have he : rank s f p = j := by omega
      rw [rank,he] at ht; dsimp only at ht
      split at ht <;> omega
    · intro ht
      by_cases h : j + f j < p
      · omega
      have hge : j ≤ rank s f p := by
        apply Nat.le_of_not_gt
        intro hb
        have hs : rank s f p ≤ s := by omega
        have lt := hf.mono _ _ (Nat.le_of_lt hb) hj
        have hx := ih hs
        omega
      have he : rank s f p = j := by omega
      rw [rank,he]
      simp [hj, show j + f j = p by omega]

def chunk (s : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, p => (rank s f (p+1) - rank s f p) + 2 * chunk s f w (p+1)

theorem chunk_lt (s : Nat) (f : Nat → Nat) (w p : Nat) :
    chunk s f w p < 2^w := by
  induction w generalizing p with
  | zero => simp [chunk]
  | succ w ih =>
    have hx := rank_step s f p
    rw [chunk, Nat.pow_succ]
    have hy := ih (p+1)
    omega

def pop : Nat → Nat → Work Nat
  | 0, _ => ⟨0,2⟩
  | k+1, x =>
    let z := pop k (x/2)
    ⟨x%2+z.val, z.time+12⟩

theorem pop_time (k x : Nat) : (pop k x).time = 2+12*k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [pop,ih,Nat.mul_succ,Nat.add_assoc]

theorem pop_rank (s : Nat) (f : Nat → Nat) {k w : Nat} (hk : k ≤ w) (p : Nat) :
    rank s f p + (pop k (chunk s f w p)).val = rank s f (p+k) := by
  induction k generalizing p w with
  | zero => simp [pop]
  | succ k ih =>
    cases w with
    | zero => omega
    | succ w =>
      have hx := rank_step s f p
      have hy := ih (show k ≤ w by omega) (p+1)
      have hz : p + (k+1) = p+1+k := by omega
      rw [pop,chunk, hz]
      dsimp only
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by decide)]
      have hd : rank s f (p+1) - rank s f p < 2 := by omega
      rw [Nat.mod_eq_of_lt hd,Nat.div_eq_of_lt hd,Nat.zero_add]
      omega

def blocks (s w : Nat) := 2*s/w+1
def slots (s w : Nat) := blocks s w + blocks s w

def write (s w : Nat) (f : Nat → Nat) : Mem :=
  append (blocks s w)
    (fun i => rank s f (i*w))
    (fun i => chunk s f w (i*w))

def readRank (s w : Nat) (mem : Mem) (p : Nat) : Work Nat :=
  let i := p/w
  let x := (mem (blocks s w+i)).toNat
  let a := pop (p%w) x
  ⟨(mem i).toNat + a.val, 24+a.time⟩

theorem readRank_time {w : Nat} (hw : 0 < w) (s : Nat) (mem : Mem) (p : Nat) :
    (readRank s w mem p).time ≤ 26+12*w := by
  simp only [readRank,pop_time]
  have ht := Nat.mod_lt p hw
  omega

theorem readRank_eq {s w p : Nat} {f : Nat → Nat} {mem : Mem}
    (hw : 0 < w) (hp : p ≤ 2*s) (hm : Agrees (slots s w) mem (write s w f)) :
    (readRank s w mem p).val = rank s f p := by
  have hi : p/w < blocks s w := Nat.lt_succ_of_le (Nat.div_le_div_right hp)
  have hx := left_part hm _ hi
  have hy := right_part hm _ hi
  dsimp only [view] at hy
  simp only [readRank,hx,hy,Int.toNat_natCast]
  rw [pop_rank s f (Nat.le_of_lt (Nat.mod_lt p hw)), Nat.mul_comm, Nat.div_add_mod]

end RangeMode.Unary
