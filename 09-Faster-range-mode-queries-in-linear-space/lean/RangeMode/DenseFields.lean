module

public import RangeMode.DenseOrder

@[expose] public section

namespace RangeMode.Dense
open Probe Packed Thin Digits Deep Fringe Ladder

abbrev Maps := Nat → Nat → Nat → Nat

structure Fields where
  tag : Book
  position : Maps
  key : Maps

def tagOf (a : Ref.Core) (P : Prefixes) (g k : Nat) :=
  if a.free P g k then a.b.Z*4 else pair 4 (a.choice P g k) (a.shift P g k)

def describe (a : Ref.Core) (P : Prefixes) : Fields where
  tag := tagOf a P
  position := fun u h k => rank a.b.p.D (delta a P u h) k
  key := fun u h i => atRank a.b.p.D (delta a P u h) i

def mapWords (a : Ref.Core) := a.b.Z*(a.b.p.G*a.b.p.D)
def fieldWords (a : Ref.Core) := a.b.p.G*a.b.p.D + (mapWords a+mapWords a)
def mapData (a : Ref.Core) (f : Maps) :=
  pack (a.b.p.G*a.b.p.D) fun u => pack a.b.p.D fun h k => f u h k
def write (a : Ref.Core) (P : Prefixes) : Mem :=
  let x := describe a P
  append (a.b.p.G*a.b.p.D) (pack a.b.p.D fun g k => x.tag g k)
    (append (mapWords a) (mapData a x.position) (mapData a x.key))

def readMap (a : Ref.Core) (m : Mem) : Maps := fun u g k =>
  (view (view m (u*(a.b.p.G*a.b.p.D))) (g*a.b.p.D) k).toNat
def read (a : Ref.Core) (m : Mem) : Fields :=
  let x := view m (a.b.p.G*a.b.p.D)
  ⟨fun g k => (view m (g*a.b.p.D) k).toNat,readMap a x,readMap a (view x (mapWords a))⟩

structure Accurate (a : Ref.Core) (P : Prefixes) (x : Fields) : Prop where
  tag : ∀ g < a.b.p.G, ∀ k < a.b.p.D, x.tag g k = tagOf a P g k
  position : ∀ u < a.b.Z, ∀ h < a.b.p.G, ∀ k < a.b.p.D,
    x.position u h k = rank a.b.p.D (delta a P u h) k
  key : ∀ u < a.b.Z, ∀ h < a.b.p.G, ∀ i < a.b.p.D,
    x.key u h i = atRank a.b.p.D (delta a P u h) i

theorem precise (a : Ref.Core) (P : Prefixes) : Accurate a P (describe a P) :=
  ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩

theorem read_ok {a : Ref.Core} {P : Prefixes} {m : Mem}
    (hm : Agrees (fieldWords a) m (write a P)) : Accurate a P (read a m) := by
  constructor
  · intro g hg k hk
    exact congrArg Int.toNat (pack_at (left_part hm) hg k hk)
  · intro u hu h hh k hk
    exact congrArg Int.toNat (pack_at (pack_at (left_part (right_part hm)) hu) hh k hk)
  · intro u hu h hh k hk
    exact congrArg Int.toNat (pack_at (pack_at (right_part (right_part hm)) hu) hh k hk)

theorem tag_iff {a : Ref.Core} {P : Prefixes} {g k u v : Nat} (hu : u < a.b.Z) (hv : v < 4) :
    tagOf a P g k = pair 4 u v ↔
      a.free P g k = false ∧ a.choice P g k = u ∧ a.shift P g k = v := by
  cases e : a.free P g k with
  | true =>
    have hh := pair_lt hu hv
    simp [tagOf,e,Nat.ne_of_gt hh]
  | false =>
    have hh := (Ref.Core.assigned e).2.1
    simp only [tagOf,e,Bool.false_eq_true,ite_false,true_and]
    constructor
    · intro he
      have he₁ := congrArg (· / 4) he
      have he₂ := congrArg (· % 4) he
      simp only [pair_fst hh,pair_snd hh,pair_fst hv,pair_snd hv] at he₁ he₂
      exact ⟨he₁,he₂⟩
    · rintro ⟨rfl,rfl⟩; rfl

end RangeMode.Dense
