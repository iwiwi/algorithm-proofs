module

public import RangeMode.TintResult
public import RangeMode.TwinEngine

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

structure Strip (q : Common) where
  p : Ladder.Span
  eqB : p.B=q.B
  eqQ : p.Q=q.Q
  bins : Meet.Bundle
  eqt : bins.t=q.s.t
  eqB' : bins.B=q.B
  bucket : Nat
  bp : 0 < bucket
  zone : q.s.w^2*bucket ≤ q.s.U
  d : Nat
  hd : d ≤ bins.r
  pace : p.u*zeta d=q.s.t
  step : q.s.w*bucket=8*(2^d*(q.B*q.s.t))
  divides : p.u ∣ q.a.b.M
  room : q.Q*q.a.b.p.G*(1+3*bins.groups) < 2^(4*q.a.b.p.l)
  big : 4*q.a.b.p.l*(4*(bins.Z^4+1)) ≤ q.B

namespace Strip
variable {q : Common}

def kit (z : Strip q) : Clip.Kit := ⟨z.bins,z.d,z.hd⟩
def grid (z : Strip q) : Twin.Grid :=
  ⟨q.s,z.bins,z.bucket,z.bp,z.eqt,z.eqB',z.zone⟩

def G (_z : Strip q) := q.a.b.p.G
def D (z : Strip q) := z.grid.D
def largeCount (z : Strip q) := q.s.delay*z.grid.types*z.G
def cat (z : Strip q) : Tint.Catalog :=
  ⟨z.kit,q.Q*z.G,z.largeCount,z.p.z.q*2⟩

theorem range (z : Strip q) : Tint.Range z.kit z.cat.R (4*q.a.b.p.l) :=
  ⟨z.room,by change _ ≤ z.bins.B; rw [z.eqB']; exact z.big⟩
theorem register (z : Strip q) : Register q.a.b.p.l z.kit.t := by
  change Register _ z.bins.t
  rw [z.eqt]; exact q.s.reg

def select (z : Strip q) (P : Prefixes) (g : Nat) : Mask :=
  fun k => decide (k < q.s.U) && decide (0 < score P (g*z.p.u) ((g+1)*z.p.u) k)

theorem few (z : Strip q) (A : List Nat) (g : Nat) :
    z.kit.few (z.select (q.P A) g) := by
  have hv := Base.votes (p := q.p) (U := q.s.U) (Nat.le_refl _) A
    (Nat.mul_le_mul_right z.p.u (Nat.le_succ g))
  have hu : weight z.kit.span (z.select (q.P A) g) ≤ q.B*z.p.u := by
    rw [trim (D := z.kit.span) (S := z.select (q.P A) g) (d := q.s.U) z.grid.sp (fun _ hx => of_decide_eq_true (Bool.and_eq_true_iff.mp hx).1)]
    rw [Nat.succ_mul,Nat.add_sub_cancel_left] at hv
    rw [Nat.mul_comm q.B]
    apply Nat.le_trans _ hv
    apply count_le; intro k _ hk
    rw [select,Nat.succ_mul] at hk
    exact (Bool.and_eq_true_iff.mp hk).2
  have ht := Nat.mul_le_mul_left (zeta z.d) hu
  rw [Nat.mul_left_comm,Nat.mul_comm (zeta z.d) z.p.u,z.pace] at ht
  change _ ≤ z.bins.B*z.bins.t
  rw [z.eqt,z.eqB']; exact ht

end Strip

end RangeMode.Band
