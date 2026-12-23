module
public import Two.Frontier.SweepRun

@[expose] public section
namespace Two
open Machine

namespace Dimensions
variable {s : Dimensions}

theorem Ok.time (v : s.Ok) (j n : Nat) :
    group s.H j (s.H*(n*s.workload)) ≤ amp s.H 25 4 n := by
  have a : levels s.P+1≤s.H := Nat.le_trans (Nat.le_succ _) v.2.2
  have e : s.workload ≤ s.H+s.H+s.H := Nat.add_le_add_right (Nat.add_le_add_right a _) _
  refine Nat.le_trans (group_grow _ _ (Nat.mul_le_mul_left s.H
    (Nat.mul_le_mul_left n e))) ?_
  rw [Nat.mul_add n,Nat.mul_add n,Nat.mul_add,Nat.mul_add,group,amp_add,amp_add,Nat.mul_comm n s.H,
    ←amp_scale,←amp_scale,←amp_more,←amp_more]
  have p := v.2.1
  have := p.boost 23 4 n
  have := p.boost 24 4 n
  simp only [Nat.reduceAdd] at *
  omega

end Dimensions

namespace Grove
variable {s : Dimensions} {g : Grove}

theorem Good.tree (v : g.Good s) :
    g.credits s ≤ amp s.H 44 3 g.base + amp s.H 44 5 g.age := by
  have p := v.ok.2.1
  have y := v.clean.crown.loc.live.hi g.frames.head.width 1
  rw [v.sum] at y
  have h : Orchard.allowance (g.zone s) g.agenda g.frames.head ≤
      amp s.H 43 2 g.base + amp s.H 43 4 g.age := by
    rw [Orchard.allowance]
    change amp s.H 37 2 g.base + amp s.H 18 0 _ ≤ _
    apply Nat.add_le_add (p.raise (by decide) (by decide) _)
    rw [amp_stack s.H 25 4 18 0]
    exact amp_mono _ _ _ (Nat.le_trans (group_grow _ _ y) (v.ok.time _ _))
  apply Nat.le_trans v.clean.bound
  refine Nat.le_trans (Nat.mul_le_mul_left _ h) ?_
  have a := Nat.le_trans (Nat.le_succ _) v.ok.2.2
  rw [Nat.mul_add]
  exact Nat.add_le_add (amp_hm a 43 2 _) (amp_hm a 43 4 _)

theorem Good.bound (v : g.Good s) :
    g.cost s ≤ amp s.H 45 1 g.base + amp s.H 45 3 g.age := by
  have p := v.ok.2.1
  have q := v.tree
  rw [amp_more s.H 44 2,amp_more s.H 44 1,amp_more s.H 44 4,
    amp_more s.H 44 3,←Nat.mul_add,←Nat.mul_add,←Nat.mul_assoc,←Nat.pow_two] at q
  have z := Nat.div_le_div_right (c:=s.H^2) q
  rw [Nat.mul_div_cancel_left _ (Nat.pow_pos p.pos)] at z
  have := p.boost 44 1 g.base
  have := p.minAmp 44 3 g.age
  have := p.boost 44 3 g.age
  unfold cost
  simp only [Nat.reduceAdd] at *
  omega

end Grove
end Two
