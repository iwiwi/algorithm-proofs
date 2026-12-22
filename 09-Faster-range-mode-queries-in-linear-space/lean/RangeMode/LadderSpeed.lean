module

public import RangeMode.LadderProduct

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

namespace Scale

theorem bill (a : Scale) (side : Bool) : (a.plan side).time ≤ (charge a.e.c+5000)*a.e.B := by
  change 512+a.e.frame.num*(a.H.time a.rawCharge+256)+a.e.E*(16+Frame.prodTime) ≤ _
  have := a.e.chunk
  have := a.e.bp
  have := a.e.classes_small
  have := a.H_cost
  rw [Nat.mul_add,Nat.add_mul]
  unfold Frame.prodTime; omega

theorem payment (a : Scale) (side : Bool) :
    (a.plan side).queryTime ≤ (380000+4*charge a.e.c)*a.e.B := by
  have h₁ := a.bill side
  rw [Nat.add_mul] at h₁
  have h₂ : (a.plan side).b.p.charges ≤ 72000*a.e.B := a.e.charged
  have h₃ : (a.plan side).b.num ≤ a.e.B := a.e.classes_small
  have := a.e.bp
  rw [Gate.Plan.queryTime,Gate.Plan.runTime,Nat.add_mul,Nat.mul_assoc 4]
  omega

def speed (c : Bulk.Core) := 1300000+12*charge c

end Scale

namespace Stage

theorem vote_cost (s : Stage) (side : Bool) :
    s.p.voteTime (s.grid side) ≤ 400000*s.e.B+4*(Scale.charge s.e.c*s.e.B) := by
  have hh := s.payment side
  rw [Nat.add_mul,Nat.mul_assoc 4] at hh
  have := s.e.bp
  change 1024+(s.plan side).queryTime+5120*s.e.B ≤ _
  omega

theorem level_speed (s : Stage) : s.level.time ≤ Scale.speed s.e.c*s.e.B := by
  have ht : s.level.s.seekTime ≤ 600*s.e.B := by
    have := s.e.room
    change 258+138*(s.e.d+s.e.u+s.e.v-s.l+1) ≤ _
    omega
  have hl : s.p.voteTime s.level.L ≤ 400000*s.e.B+4*(Scale.charge s.e.c*s.e.B) :=
    s.vote_cost false
  have hr : s.p.voteTime s.level.R ≤ 400000*s.e.B+4*(Scale.charge s.e.c*s.e.B) :=
    s.vote_cost true
  have := s.e.bp
  rw [Level.time,Scale.speed,Nat.add_mul,Nat.mul_assoc 12]
  omega

end Stage

namespace Scale

def series (a : Scale) : Series where
  p := a.p
  v := a.e.v
  f := a.layer
  z := a.fine
  b := a.e.d+a.e.u-a.e.r
  pages := a.pages
  T := speed a.e.c*a.e.B
  enabled := a.e.config.enabled
  fine := a.bottom
  fineB := rfl
  fineQ := a.e.frame_Q.symm
  micro := rfl
  cells := by change a.pages*a.e.t*a.e.t = a.d*a.e.frame.Q; rw [a.e.frame_Q,a.slots]
  ratio := a.ratio
  width := fun l _ => a.spacing l
  budget := by
    intro l _
    change 4*(a.e.frame.Q*a.e.B) ≤ (a.row l).shape.U*(a.row l).F
    rw [a.e.frame_Q,a.e.cover,(a.row l).volume]
    change 4*a.e.N ≤ 8*a.e.N; omega
  speed := fun l _ => (a.row l).level_speed

def index (a : Scale) : Index where
  s := a.series
  z := a.e.config
  sameB := rfl
  sameQ := rfl
  sameF := a.top.symm

theorem covered (a : Scale) : a.index.Q*a.index.B = a.e.N := a.e.allocated

def factorT (c : Bulk.Core) := 500000+4*Scheme.charge c+2*speed c

theorem time (a : Scale) : a.index.time ≤ factorT a.e.c*a.e.B := by
  have ht := a.e.time_le
  rw [Nat.add_mul,Nat.mul_assoc 4] at ht
  have hh : a.series.shortTime ≤ 600*a.e.B := by
    have := a.e.room
    change 230+138*(a.e.d+a.e.u+1)+84*a.e.B ≤ _
    omega
  have := a.e.room
  change 1280+a.e.frame.highTime a.e.B+
    (260+32*(a.e.v+1)+2*(speed a.e.c*a.e.B)+a.series.shortTime)+3000*a.e.B+1000 ≤ _
  rw [factorT,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 4,Nat.mul_assoc 2]
  omega

end Scale

end RangeMode.Ladder
