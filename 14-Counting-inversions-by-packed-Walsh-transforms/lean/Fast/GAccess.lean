module

public import Fast.GFrame
public import Inv.Plane

@[expose] public section
namespace Fast.Geo
open Inv Inv.RAM Fast.Tab

def width (n : ℕ) := Arith.wide (scale n)
def cap (n : ℕ) := 256*(n+1)
def off (n : ℕ) := 128*(n+1)
abbrev Step (n : ℕ) := Run (width n) (cap n)
abbrev Read (n : ℕ) := Eval (width n) (cap n)
abbrev Saved (n : ℕ) := Keep (off n)
abbrev localSize (n : ℕ) := Shift.capacity (scale n)

def base : E := .bin .shl (.reg 0 + 1) 7
def cur : E := .reg 1
def high (b : Bank) (a : E) : E := .read b (base+a)
def source (n i : ℕ) := put (init n) 1 i

variable {n i k x : ℕ} {b : Bank} {m v : Heap} {r : Tape} {e : E}

theorem fits (n : ℕ) : 32*cap n ≤ 2^width n := by
  have h := Inv.Scale.nlt n
  apply le_trans _ (Nat.pow_le_pow_right (n:=2) (by decide)
    (show (scale n).w + 1 ≤ width n from by
      rw [width,Arith.width_eq]
      unfold Inv.Scale.w
      omega))
  rw [pow_succ]
  have := (scale n).linear (le_refl _)
  unfold cap
  omega

theorem begins (n : ℕ) : localSize n ≤ off n := by
  have := Inv.Scale.nbound n
  unfold localSize Shift.capacity off
  omega

theorem off_le (n : ℕ) : off n ≤ cap n := by unfold off cap; omega

theorem local_lt (h : i ≤ n) : i < localSize n := by
  have := Inv.Scale.nlt n
  unfold localSize Shift.capacity; omega

theorem room (h : i ≤ n) : off n+i < cap n := by unfold off cap; omega

theorem low (h : i ≤ n) : i < cap n := by
  have := room h; omega

theorem small (h : i < cap n) : i < 2^width n := by
  have := fits n; omega

theorem cst (h : i ≤ 128) : Read n r m (.lit i) i := .lit (small (by unfold cap; omega))

theorem en (h : r 0=n) : Read n r m (.reg 0) n :=
  .regEq h (small (low le_rfl))

theorem es (h : r 0=n) : Read n r m base (off n) := by
  have hh := (en (m:=m) h).add (cst (i:=1) (by decide)) (small (by unfold cap; omega))
  have e : Op.shl.act (n+1) 7 = off n := by
    simp [Op.act,Nat.shiftLeft_eq,off,Nat.mul_comm]
  refine (Eval.bin (op:=.shl) hh (cst (i:=7) (by decide)) ?_ ?_).change e
  · change 7 < width n; rw [width,Arith.width_eq]; omega
  rw [e]
  exact small (by unfold cap off; omega)

@[simp] theorem source_zero (n i : ℕ) : source n i 0 = n := by simp [source,init]

theorem ec (h : i < cap n) : Read n (source n i) m cur i :=
  .regEq put_eq (small h)

theorem ea (h : r 0=n) (he : Read n r m e i) (hl : i ≤ n) :
    Read n r m (base+e) (off n+i) := (es h).add he (small (room hl))

theorem fetch (h : r 0=n) (he : Read n r m e i) (hl : i ≤ n)
    (hv : m b (off n+i)=x) (hw : x < 2^width n) :
    Read n r m (high b e) x := (ea h he hl).load (room hl) hv hw

theorem room_add : base.addShift := by
  change ((E.bin .add (.reg 0) (.lit 1)).addShift ∧ E.addShift (.lit 7))
  exact ⟨⟨trivial,trivial⟩,trivial⟩

theorem high_add (he : e.addShift) (b : Bank) : (high b e).addShift :=
  ⟨room_add,he⟩

end Fast.Geo
