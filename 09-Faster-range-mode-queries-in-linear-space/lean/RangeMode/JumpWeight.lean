module

public import RangeMode.RiseRank
public import RangeMode.DeepNeighbor

@[expose] public section

namespace RangeMode.Jump
open Probe Packed Thin Digits Deep

/-- Each block has a natural interval of addresses, the half-open
range from its first value to the first value of the next block. -/
structure BoundedRow (f : Vec) (n : Nat) : Prop where
  mono : ∀ i j, i ≤ j → f i ≤ f j
  cap : ∀ i, f i ≤ n

def coarse (t : Nat) (f : Vec) := fun i => f (i*t)
def piece (t : Nat) (f : Vec) (u : Nat) := fun i => f (u*t+i)
def change (f : Vec) : Mask := fun i => decide (f i < f (i+1))

theorem BoundedRow.coarse {n : Nat} {f : Vec} (h : BoundedRow f n) (t : Nat) :
    BoundedRow (Jump.coarse t f) n :=
  ⟨fun _ _ hi => h.mono _ _ (Nat.mul_le_mul_right t hi),fun _ => h.cap _⟩

theorem BoundedRow.piece {n : Nat} {f : Vec} (h : BoundedRow f n) (t u : Nat) :
    BoundedRow (Jump.piece t f u) n :=
  ⟨fun _ _ hi => h.mono _ _ (Nat.add_le_add_left hi _),fun _ => h.cap _⟩

theorem BoundedRow.row {n : Nat} {f : Vec} (h : BoundedRow f n) : Rise.Row f n n := by
  refine ⟨h.mono,?_,h.cap⟩
  intro i j hij
  by_cases hi : i = j
  · subst i; omega
  have := Nat.le_mul_of_pos_left n (show 0 < j-i by omega)
  have := h.cap j; omega

theorem grew {n : Nat} {f : Vec} (h : BoundedRow f n) (i : Nat) :
    f 0 + Rise.rank f i ≤ f i := by
  induction i with
  | zero => simp [Rise.rank]
  | succ i ih =>
    have := h.mono i (i+1) (by omega)
    rw [Rise.rank]
    split <;> omega

theorem pop_rank (f : Vec) (i : Nat) : weight i (change f) = Rise.rank f i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold weight at *
    rw [total,ih,Rise.rank]
    simp [change,bit]

def cells (t : Nat) := 2^t*t
def table (t : Nat) : Mem := pack t (fun s a => weight a (marked s))
def pop (t : Nat) (m : Mem) (s a : Nat) := (m (pair t s a)).toNat

theorem pop_at {t a : Nat} {m : Mem} (hm : Agrees (cells t) m (table t))
    (ha : a < t) (f : Vec) :
    pop t m (maskWord t (change f)) a = Rise.rank f a := by
  rw [pop]
  have h := pack_at hm (maskWord_lt t (change f)) _ ha
  refine Eq.trans (congrArg Int.toNat h) ?_
  rw [Int.toNat_natCast,← pop_rank]
  exact total_congr fun i hi => congrArg bit (maskWord_at (Nat.lt_trans hi ha) _)

def owner (q t : Nat) (f : Vec) (x : Nat) := threshold q (coarse t f) (x+1)-1

theorem owns {n q t u x : Nat} {f : Vec} (h : BoundedRow f n) (hu : u < q)
    (hx : f (u*t) ≤ x) (hy : x < f ((u+1)*t)) :
    owner q t f x = u := by
  let k := threshold q (coarse t f) (x+1)
  have hlo : ¬k ≤ u := fun h' => Nat.not_lt_of_le hx ((threshold_spec (h.coarse t).mono hu _).mp h')
  have hhi : k ≤ u+1 := by
    by_cases he : u+1 < q
    · exact (threshold_spec (h.coarse t).mono he _).mpr hy
    · exact Nat.le_trans (threshold_le ..) (by omega)
  change k-1 = _
  omega

end RangeMode.Jump
