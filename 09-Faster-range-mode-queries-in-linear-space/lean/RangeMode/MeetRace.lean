module

public import RangeMode.MeetView

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

def race (f : Vec) (u : Nat → Work Nat) (n : Nat) : Work Nat :=
  let j := Directory.champion (fun i => f (u i).val) n
  ⟨(u j).val,128+2048*n+total n (fun i => (u i).time)⟩

theorem race_ok (f : Vec) (u : Nat → Work Nat) {n : Nat} (hn : 0 < n) :
    ∀ i < n, f (u i).val ≤ f (race f u n).val :=
  (Directory.champion_spec hn (fun i => f (u i).val)).2

def least (n : Nat) (f : Vec) :=
  Directory.champion (fun i => f (Directory.champion f n) - f i) n

theorem least_spec {n : Nat} (h : 0 < n) (f : Vec) :
    least n f < n ∧ n*f (least n f) ≤ total n f := by
  obtain ⟨hl,hh⟩ := Directory.champion_spec h (fun i => f (Directory.champion f n) - f i)
  refine ⟨hl,?_⟩
  rw [← total_const]; apply total_le
  intro i hi
  have he := hh i hi
  have := (Directory.champion_spec h f).2 _ hl
  unfold least
  omega

namespace Atlas

theorem mean {a : Atlas} {l r : Items} (hl : a.small l) (hr : a.small r) :
    total a.seeds (a.quote l r) ≤
      a.seeds*(256*(a.t*a.t + l.n + r.n + a.t*l.trueHits r)) := by
  have hh := Shape.mean (left hl hr) (right hl hr)
  rw [shape,a.reg,Nat.mul_left_comm] at hh
  unfold quote
  rw [total_add,total_const]
  apply Nat.le_trans (Nat.add_le_add_left hh _)
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hu := capacity hl hr
  have := Nat.le_mul_of_pos_left a.t a.tp
  change 128*a.t+86*((a.shape l r).m+a.t*l.trueHits r) ≤ _
  omega

end Atlas

abbrev Lists := Nat → Items

structure Bundle extends Atlas where
  groups : Nat
  B : Nat
  gp : 0 < groups
  count : groups*toAtlas.t = B

namespace Bundle

def good (p : Bundle) (x : Lists) :=
  (∀ i < p.groups, p.small (x i)) ∧ total p.groups (fun i => (x i).n) ≤ 9*p.B*p.t

def budget (p : Bundle) (x y : Lists) :=
  total p.groups (fun i => (x i).trueHits (y i)) ≤ 8*p.B

def charge (p : Bundle) (x y : Lists) (s : Nat) :=
  total p.groups fun i => p.quote (x i) (y i) s

def seed (p : Bundle) (x y : Lists) := least p.seeds (p.charge x y)

end Bundle

end RangeMode.Meet
