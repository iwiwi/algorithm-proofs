module

public import RangeMode.SiftGather

@[expose] public section

namespace RangeMode.Sift
open Probe Packed Thin Digits Deep Fringe Ladder

/-- The list of passes and the physical data read at one query. -/
structure Circuit where
  depth : Nat
  n : Nat → Nat
  U : Nat
  shape : Nat → Format
  z : Nat → Pass
  before : ∀ i < depth, (z i).p = shape i
  after : ∀ i < depth, (z i).q = shape (i+1)
  step : ∀ i < depth, n i = 2*n (i+1)
  span : ∀ i ≤ depth, n i*(shape i).n = U

structure Wires where
  tab : Nat → Mem
  left : Nat → Mem
  right : Nat → Mem
  last : Mem

structure Inputs where
  S : Mask
  X : Nat → Vec
  Y : Nat → Vec

namespace Inputs

def keep (x : Inputs) : Nat → Mask
  | 0 => x.S
  | i+1 => fun k => x.keep i k && Pass.check (x.X i) (x.Y i) k

theorem last {x : Inputs} {i k : Nat} (h : x.keep (i+1) k) : x.X i k = x.Y i k :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

theorem retained {x : Inputs} {k : Nat} (hs : x.S k) (n : Nat)
    (h : ∀ i < n, x.X i k = x.Y i k) : x.keep n k := by
  induction n with
  | zero => exact hs
  | succ i ih =>
    exact Bool.and_eq_true_iff.mpr ⟨ih fun j hj => h j (by omega),decide_eq_true (h i (by omega))⟩

end Inputs

namespace Circuit

def exec (p : Circuit) (m : Wires) (w : Stream) : Nat → Work Stream
  | 0 => ⟨w,16⟩
  | i+1 =>
    let y := p.exec m w i
    Work.charge (256+y.time) ((p.z i).advance (p.n (i+1)) (m.tab i) (m.left i) (m.right i) y.val)

def run (p : Circuit) (m : Wires) (w : Stream) (f : Vec) : Work Nat :=
  let v := p.exec m w p.depth
  Work.charge (64+v.time) (winner (p.shape p.depth) m.last v.val (p.n p.depth) f)

structure Ready (p : Circuit) (m : Wires) (x : Inputs) : Prop where
  links : ∀ i < p.depth, (p.z i).Ready (p.n i) (x.X i) (x.Y i) (m.tab i) (m.left i) (m.right i)
  last : Agrees (p.shape p.depth).cells m.last (p.shape p.depth).table

def Live (p : Circuit) (m : Wires) (w : Stream) (x : Inputs) (i : Nat) :=
  Fits (p.shape i) (p.n i) (x.keep i) (p.exec m w i).val

theorem exec_ok {p : Circuit} {m : Wires} {w : Stream} {x : Inputs} (h : p.Ready m x)
    (hw : Fits (p.shape 0) (p.n 0) x.S w) {i : Nat} (hi : i ≤ p.depth) : p.Live m w x i := by
  induction i with
  | zero => exact hw
  | succ i ih =>
    have hh := h.links i hi
    have ha := ih (by omega)
    rw [Live,← p.before _ hi,p.step _ hi] at ha
    rw [p.step _ hi] at hh
    rw [Live,← p.after _ hi]
    exact Pass.advance_ok hh ha

def liveWords (p : Circuit) (m : Wires) (w : Stream) (i : Nat) :=
  used (p.n i) (p.exec m w i).val

theorem exec_time (p : Circuit) (m : Wires) (w : Stream) {i : Nat} (hi : i ≤ p.depth) :
    (p.exec m w i).time ≤ 16+384*i+256*total i (p.liveWords m w) := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have hh := ih (by omega)
    have ht := (p.z i).advance_time (p.n (i+1)) (m.tab i) (m.left i) (m.right i) (p.exec m w i).val
    rw [← p.step _ hi] at ht
    rw [exec,total]
    dsimp only [Work.charge,liveWords] at *
    omega

end Circuit

end RangeMode.Sift
