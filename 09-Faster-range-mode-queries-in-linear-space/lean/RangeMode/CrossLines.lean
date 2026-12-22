module

public import RangeMode.CrossJoin

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

/-- The fine grid has Q = D w² endpoints. A coarse cut at
index g*w is queried against an arbitrary fine cut. -/
structure Grid where
  s : Spec
  D : Nat
  F : Nat
  a : Nat
  hF : F = 2^a
  Y : Nat
  pos : 0 < Y

namespace Grid
open Fringe

def groups (p : Grid) := p.D*p.s.w
def Q (p : Grid) := p.groups*p.s.w

/-- r = true stores the number of left cuts that succeed. The
other orientation stores the number of failed right cuts. -/
def destination (p : Grid) (A : List Nat) (r : Bool) (f g : Nat) :=
  if r then
    threshold p.Q (fun i => if f ≤ p.s.top A i (g*p.s.w) then 0 else 1) 1
  else threshold p.Q (p.s.top A (g*p.s.w)) f

theorem monotone (p : Grid) (A : List Nat) (r : Bool) (f : Nat) :
    Contour.Row p.Q (p.destination A r f) := by
  constructor
  · intro i j hij
    have hh := Nat.mul_le_mul_right p.s.B (Nat.mul_le_mul_right p.s.w hij)
    cases r
    · apply count_le; intro k _ h
      have hu := Contour.peak_left A hh (k*p.s.B)
      replace h := of_decide_eq_true h; apply decide_eq_true; unfold Spec.top at h ⊢; omega
    · apply count_le; intro k _ h
      have hu := peak_mono A (k*p.s.B) hh
      replace h := of_decide_eq_true h; apply decide_eq_true; unfold Spec.top at h ⊢
      dsimp +instances only at h ⊢
      split at h <;> split <;> omega
  · intro g; unfold destination; split <;> exact threshold_le _ _ _

theorem first_ok {p : Grid} {A : List Nat} {j g f : Nat} (hj : j < p.Q) :
    p.destination A false f g ≤ j ↔ f ≤ p.s.top A (g*p.s.w) j :=
  threshold_spec (fun _ _ h => peak_mono A _ (Nat.mul_le_mul_right p.s.B h)) hj f

theorem last_ok {p : Grid} {A : List Nat} {i g f : Nat} (hi : i < p.Q) :
    i < p.destination A true f g ↔ f ≤ p.s.top A i (g*p.s.w) := by
  let v := fun i => if f ≤ p.s.top A i (g*p.s.w) then 0 else 1
  have hv (a b : Nat) (h : a ≤ b) : v a ≤ v b := by
    have hm := Contour.peak_left A (Nat.mul_le_mul_right p.s.B h) (g*p.s.w*p.s.B)
    dsimp +instances only [v,Spec.top]
    split <;> split <;> omega
  have hh := threshold_spec hv hi 1
  change i < threshold p.Q v 1 ↔ _
  by_cases he : f ≤ p.s.top A i (g*p.s.w)
  · have ht : v i = 0 := ite_eq_left he
    omega
  · have ht : v i = 1 := ite_eq_right he
    omega

def upperPart (p : Grid) (f : Vec) := fun i => f i/p.s.w
def lowerPart (p : Grid) (f : Vec) (g : Nat) :=
  encode p.s.w p.s.w (fun j => f (pair p.s.w g j)%p.s.w)

def lineSize (p : Grid) := Contour.rowWords p.D+p.D
def line (p : Grid) (f : Vec) :=
  append (Contour.rowWords p.D) (Contour.rowMem p.D p.s.w (p.upperPart f))
    (fun g => p.lowerPart f g)

def readLine (p : Grid) (tab a : Mem) (i : Nat) :=
  let u := Contour.atRow p.D p.s.w tab a i
  let m := view a (Contour.rowWords p.D)
  u*p.s.w + lane p.s.w (m (i/p.s.w)).toNat (i%p.s.w)

theorem line_ok {p : Grid} {m tab : Mem} {f : Vec} {i : Nat}
    (h : Contour.Row p.Q f) (ht : Agrees (Contour.selWords p.s.w) tab (Contour.selTable p.s.w))
    (hm : Agrees p.lineSize m (p.line f)) (hi : i < p.groups) :
    p.readLine tab m i = f i := by
  have hu : Contour.Row p.groups (p.upperPart f) := by
    constructor
    · intro a b hh; exact Nat.div_le_div_right (h.mono a b hh)
    · intro b; exact Nat.le_trans (Nat.div_le_div_right (h.bound b))
        (Nat.le_of_eq (Nat.mul_div_cancel _ p.s.hw))
  have hx := Contour.atRow_ok hu p.s.hw rfl ht (left_part hm) hi
  have he : i/p.s.w < p.D := (Nat.div_lt_iff_lt_mul p.s.hw).mpr hi
  have hb := right_part hm _ he
  have hl (j : Nat) (_ : j < p.s.w) :
      f (pair p.s.w (i/p.s.w) j)%p.s.w < p.s.w := Nat.mod_lt _ p.s.hw
  simp only [readLine,hx,hb,upperPart,lowerPart,Int.toNat_natCast,
    read_lane hl (Nat.mod_lt i p.s.hw),Rule.pair_eta,Nat.div_add_mod']

def halfSize (p : Grid) := p.F*p.lineSize
def lines (p : Grid) (A : List Nat) (r : Bool) :=
  pack p.lineSize fun k => p.line (p.destination A r (k+1))

def memory (p : Grid) (A : List Nat) :=
  append (Contour.selWords p.s.w) (Contour.selTable p.s.w)
    (append p.halfSize (p.lines A false) (p.lines A true))

def cells (p : Grid) := Contour.selWords p.s.w+(p.halfSize+p.halfSize)

def dest (p : Grid) (m : Mem) (r : Bool) (f g : Nat) :=
  let b := view m (Contour.selWords p.s.w)
  let a := if r then view b p.halfSize else b
  p.readLine m (view a ((f-1)*p.lineSize)) g

theorem dest_ok {p : Grid} {A : List Nat} {m : Mem} {g f : Nat}
    (hm : Agrees p.cells m (p.memory A)) (hg : g < p.groups)
    (hp : 0 < f) (hf : f ≤ p.F) (r : Bool) :
    p.dest m r f g = p.destination A r f g := by
  have hh := right_part hm
  have hv : f-1 < p.F := by omega
  have hv' : Agrees p.halfSize (if r then view (view m (Contour.selWords p.s.w)) p.halfSize
    else view m (Contour.selWords p.s.w)) (p.lines A r) := by
    cases r
    · exact left_part hh
    · exact right_part hh
  have he := line_ok (p.monotone A r (f-1+1)) (left_part hm) (pack_at hv' hv) hg
  unfold dest; rw [he,Nat.sub_add_cancel hp]

end Grid

end RangeMode.Cross
