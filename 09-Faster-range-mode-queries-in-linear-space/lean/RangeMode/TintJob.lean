module

public import RangeMode.TintBound

@[expose] public section

namespace RangeMode.Tint
open Probe Packed Thin Digits Deep Fringe Ladder Meet Clip Sweep

structure Job where
  S : Mask
  T : Mask
  F : Mask
  X : Vec
  Y : Vec

namespace Job

def l (x : Job) (p : Kit) := p.bins x.S x.X
def r (x : Job) (p : Kit) := p.bins x.T x.Y
def f (x : Job) (p : Kit) := p.bins x.F x.X
def localCost (x : Job) (p : Kit) (j s : Nat) :=
  p.z.quote (x.l p j) (x.r p j) (x.f p j) s
def good (x : Job) (p : Kit) :=
  p.many x.S ∧ p.many x.T ∧ p.few x.F ∧ weight p.span (p.shared x.S x.T x.X x.Y) ≤ 8*p.B

theorem ceiling (x : Job) (p : Kit) (j s : Nat) : x.localCost p j s ≤ p.Z^4 :=
  wild (p.z.tileAt (x.l p j) (x.r p j) (x.f p j)) _ _ _ _
    (Atlas.left (p.pieces x.S x.X j) (p.pieces x.T x.Y j))

theorem mean {x : Job} {p : Kit} (h : x.good p) :
    total p.seeds (fun s => total p.groups (fun j => x.localCost p j s)) ≤
      p.seeds*(78848*(p.B*p.t)) := by
  apply Nat.le_trans (Kit.average h.1 h.2.1 h.2.2.1 x.X x.Y)
  apply Nat.mul_le_mul_left
  have hh := Nat.mul_le_mul_left p.t h.2.2.2
  rw [Nat.mul_left_comm p.t 8,Nat.mul_comm p.t p.B] at hh; omega

end Job

structure Range (p : Kit) (R L : Nat) : Prop where
  room : R*(1+3*p.groups) < 2^L
  big : L*(4*(p.Z^4+1)) ≤ p.B

def make (p : Kit) (R : Nat) (jobs : Nat → Job) : Balance.Table where
  requests := R
  choices := p.seeds
  rounds := p.groups
  cap := p.Z^4
  options := p.sp
  value := fun i => (jobs i).localCost p

def seed (p : Kit) (R : Nat) (jobs : Nat → Job) := (make p R jobs).game.seed
theorem seed_lt (p : Kit) (R : Nat) (jobs : Nat → Job) (j : Nat) :
    seed p R jobs j < p.seeds := (make p R jobs).game.seed_lt _

def Works (x : Job) (p : Kit) (s : Vec) :=
  (∀ j < p.groups, s j < p.seeds) ∧
  total p.groups (fun j => x.localCost p j (s j)) ≤ 320000*(p.B*p.t)

theorem selected {p : Kit} {R L i : Nat} {jobs : Nat → Job} (h : Range p R L)
    (hi : i < R) (hx : (jobs i).good p) : Works (jobs i) p (seed p R jobs) := by
  have ht : (make p R jobs).Fits := fun _ _ _ _ _ _ => Job.ceiling ..
  have hh : total p.groups (fun j => (jobs i).localCost p j (seed p R jobs j)) <
      L*(4*(p.Z^4+1))+4*(78848*(p.B*p.t)+p.groups) :=
    Balance.Table.simultaneous ht h.room hi (Job.mean hx)
  have := h.big; have := p.count_le; have := Nat.le_mul_of_pos_right p.B p.tp
  exact ⟨fun _ _ => seed_lt ..,by omega⟩

end RangeMode.Tint
