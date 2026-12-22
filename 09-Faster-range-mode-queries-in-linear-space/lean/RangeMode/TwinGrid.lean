module

public import RangeMode.TwinReverse
public import RangeMode.MeetResult

@[expose] public section

namespace RangeMode.Twin
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

structure Grid where
  s : Screen
  bins : Meet.Bundle
  bucket : Nat
  bp : 0 < bucket
  eqt : bins.t=s.t
  eqB : bins.B=s.B
  zone : s.w^2*bucket ≤ s.U

namespace Grid

def balanced (p : Grid) := p.s.w*p.bucket=p.s.B*p.s.t

def a (p : Grid) := p.s.a
def G (p : Grid) := p.a.b.p.G
def B (p : Grid) := p.s.B
def U (p : Grid) := p.s.U
def D (p : Grid) := p.s.w^2*p.bucket

def z (p : Grid) (rev : Bool) : Zone where
  a := p.a
  B := p.bucket
  s := p.s.w
  cap := p.s.z.cap
  hp := p.s.wp
  bp := p.bp
  span := p.zone
  flip := rev
  limit := p.B

def step (p : Grid) (P : Prefixes) (rev : Bool) :=
  (p.z rev).row P p.s.delay

def lost (p : Grid) (P : Prefixes) (g h : Nat) :=
  p.a.bad P p.B g h || (p.step P false).E g h || (p.step P true).E h g

def phase (p : Grid) (P : Prefixes) (rev : Bool) (u v : Nat) :=
  (p.z rev).phaseIndex P p.s.delay u v
def mask (p : Grid) (P : Prefixes) (rev : Bool) (u v : Nat) :=
  let l := p.phase P rev u v
  (p.z rev).lookup P l v ((p.z rev).code P l u v)
def patch (p : Grid) (P : Prefixes) (rev : Bool) (u v : Nat) :=
  (p.z rev).patch P (p.phase P rev u v) u

theorem contained (p : Grid) : p.D ≤ p.U := p.zone
theorem sp (p : Grid) : p.U ≤ p.bins.span := by
  rw [Meet.Bundle.span_eq,p.eqt,p.eqB]; exact p.s.quartic

theorem free {p : Grid} {P : Prefixes} {g h : Nat} (hl : p.lost P g h = false) :
    p.a.bad P p.B g h = false :=
  (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hl).1).1

theorem phase_spec {p : Grid} {P : Prefixes} {g h : Nat}
    (hg : g ≤ h) (hl : p.lost P g h = false) (rev : Bool) :
    let z := p.z rev
    let u := z.left g h
    let v := z.right g h
    let l := p.phase P rev u v
    l < p.s.delay ∧ z.short P l u v := by
  obtain ⟨hx,h₁⟩ := Bool.or_eq_false_iff.mp hl
  obtain ⟨hb,h₂⟩ := Bool.or_eq_false_iff.mp hx
  cases rev
  · exact Zone.phase_spec (z := p.z false) (P := P) (g := g) (h := h)
      (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hg,by change (!p.a.bad P p.B g h) = true; simp [hb]⟩) h₂
  · exact Zone.phase_spec (z := p.z true) (P := P) (g := h) (h := g)
      (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hg,by change (!p.a.bad P p.B g h) = true; simp [hb]⟩) h₁

end Grid

end RangeMode.Twin
