module

public import RangeMode.Rule

@[expose] public section

/-! Apply the scalar rule to digit blocks and peel one binary digit
of the inner dimension. Child matrices have fixed labels and can
therefore be precomputed without knowing the next query. -/
namespace RangeMode.Rule
open Digits

def tile (X : Matrix) (stride out z : Nat) : Matrix :=
  fun i d => X (pair stride out i) (2*z+d)

def shareL (m : Nat) (X : Matrix) (a b : Nat) : Matrix :=
  fun i z => leftForm m (tile X (rowSize m) i z) a b
def shareR (m : Nat) (Y : Matrix) (a b : Nat) : Matrix :=
  fun j z => rightForm m (tile Y (colSize m) j z) a b
def ownL (m : Nat) (X : Matrix) (h u v : Nat) : Matrix :=
  fun i z => privateL m (tile X (rowSize m) i z) h u v
def ownR (m : Nat) (Y : Matrix) (h u v : Nat) : Matrix :=
  fun j z => privateR m (tile Y (colSize m) j z) h u v

theorem six_add (f g : Nat → Nat → Int) :
    six (fun i j => f i j + g i j) = six f + six g := by
  simp only [six]
  omega

theorem entry_step (n : Nat) (A B : Matrix) (i j : Nat) :
    entry (n+1) A B i j = entry n A B i j + A i n * B j n := rfl

theorem peel {m h : Nat} (hh : h ≤ m) (d : Nat) (X Y : Matrix) (u v i j : Nat) :
    six (fun a b => entry d
      (shareL m X (ins 2 h u a) (ins 4 h v b))
      (shareR m Y (ins 2 h u a) (ins 4 h v b)) i j)
    - entry d (ownL m X h u v) (ownR m Y h u v) i j =
    entry (2*d) X Y (pair (rowSize m) i (pair (2^m) h u)) (pair (colSize m) j v) := by
  induction d with
  | zero => simp [six, entry, dot, sumI]
  | succ d ih =>
    simp only [Nat.mul_succ, entry_step, six_add]
    let U := tile X (rowSize m) i d
    let V := tile Y (colSize m) j d
    have hstep : six (fun a b =>
          shareL m X (ins 2 h u a) (ins 4 h v b) i d *
          shareR m Y (ins 2 h u a) (ins 4 h v b) j d)
        - ownL m X h u v i d * ownR m Y h u v j d =
        X (pair (rowSize m) i (pair (2^m) h u)) (2*d) * Y (pair (colSize m) j v) (2*d) +
        X (pair (rowSize m) i (pair (2^m) h u)) (2*d+1) * Y (pair (colSize m) j v) (2*d+1) :=
      rule hh U V u v
    omega

theorem row_pos (m : Nat) : 0 < rowSize m :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
theorem col_pos (m : Nat) : 0 < colSize m := Nat.pow_pos (by decide)
theorem common_pos (m : Nat) : 0 < common m :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
theorem private_pos (m : Nat) : 0 < privateCount m := Nat.mul_pos (row_pos m) (col_pos m)

def highDigit (m i : Nat) := i / 2^m
def lowDigits (m i : Nat) := i % 2^m

theorem high_ok {m i : Nat} (hi : i < rowSize m) : highDigit m i ≤ m := by
  have hh : i / 2^m < m+1 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hi
  exact Nat.le_of_lt_succ hh
theorem low_ok (m i : Nat) : lowDigits m i < 2^m := Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem pair_eta (n i : Nat) : pair n (i/n) (i%n) = i := by
  rw [pair, Nat.mul_comm, Nat.div_add_mod]

/-- Encode the six shared children of an output in the common label space. -/
def sharedId (m h u v a b : Nat) :=
  pair (4^(m+1)) (ins 2 h u a) (ins 4 h v b)

theorem shared_bound {m h u v a b : Nat} (hh : h ≤ m) (hu : u < 2^m) (hv : v < colSize m)
    (ha : a < 2) (hb : b < 3) : sharedId m h u v a b < common m :=
  pair_lt (ins_lt ha hh hu) (ins_lt (by omega : b < 4) hh hv)

def SL (m : Nat) (X : Matrix) (id : Nat) :=
  shareL m X (id / 4^(m+1)) (id % 4^(m+1))
def SR (m : Nat) (Y : Matrix) (id : Nat) :=
  shareR m Y (id / 4^(m+1)) (id % 4^(m+1))
def PL (m : Nat) (X : Matrix) (id : Nat) :=
  ownL m X (highDigit m (id / colSize m)) (lowDigits m (id / colSize m)) (id % colSize m)
def PR (m : Nat) (Y : Matrix) (id : Nat) :=
  ownR m Y (highDigit m (id / colSize m)) (lowDigits m (id / colSize m)) (id % colSize m)

def shared (m i j a b : Nat) :=
  sharedId m (highDigit m (i % rowSize m)) (lowDigits m (i % rowSize m)) (j % colSize m) a b

def own (m i j : Nat) := pair (colSize m) (i % rowSize m) (j % colSize m)

theorem shared_lt (m i j : Nat) {a b : Nat} (ha : a < 2) (hb : b < 3) :
    shared m i j a b < common m :=
  shared_bound (high_ok (Nat.mod_lt _ (row_pos m))) (low_ok _ _)
    (Nat.mod_lt _ (col_pos m)) ha hb

theorem own_lt (m i j : Nat) : own m i j < privateCount m :=
  pair_lt (Nat.mod_lt _ (row_pos m)) (Nat.mod_lt _ (col_pos m))

theorem decode (m d : Nat) (X Y : Matrix) (i j : Nat) :
    let child := fun A B => entry d A B (i/rowSize m) (j/colSize m)
    six (fun a b => child (SL m X (shared m i j a b)) (SR m Y (shared m i j a b)))
      - child (PL m X (own m i j)) (PR m Y (own m i j)) = entry (2*d) X Y i j := by
  let u := lowDigits m (i % rowSize m)
  let h := highDigit m (i % rowSize m)
  let v := j % colSize m
  have hh : h ≤ m := high_ok (Nat.mod_lt _ (row_pos m))
  have hv : v < 4^m := Nat.mod_lt _ (col_pos m)
  have ht := peel hh d X Y u v (i/rowSize m) (j/colSize m)
  have hrow : pair (2^m) h u = i % rowSize m := pair_eta _ _
  have hcol : pair (colSize m) (j / colSize m) v = j := pair_eta _ _
  rw [hrow, pair_eta, hcol] at ht
  dsimp only
  rw [← ht]
  simp only [PL, PR, own, pair_fst (Nat.mod_lt j (col_pos m)), pair_snd (Nat.mod_lt j (col_pos m))]
  congr 1
  apply six_congr
  intro a ha b hb
  have hbm := ins_lt (by omega : b < 4) hh hv
  unfold SL SR shared sharedId
  rw [pair_fst hbm, pair_snd hbm]

end RangeMode.Rule
