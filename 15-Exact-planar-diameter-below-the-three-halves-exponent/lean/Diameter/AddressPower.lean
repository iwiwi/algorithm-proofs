module

public import Diameter.DivisionPowers

@[expose] public section

/-!
# Address and binary-search limits

One capacity is used throughout. This includes the small cache in
each block and the product of the number of layers by the number of
anchors in a disk.
-/

namespace Diameter.Analysis

open Planar.QCircuit Opening Carve

variable {B W k n h f L i j H t Z N : Nat} {X Y : Type} {G : Layout X Y}
  {u : Patch G} {o : Origin G} {y : Supply o.Point k} {a : Sizes}

structure Space (B k : Nat) extends Base B k where
  room : B^(64*E) < 2^k

variable (b : Space B k)
include b

theorem Space.fits (q : Power B n i) (e : i ≤ 64*E) : n < 2^k :=
  Nat.lt_of_le_of_lt (q.lift b.two e) b.room

theorem Space.layout (size : MapSize B n h f) (names : Power B a.R (1434*Q)) :
    Clear a n h f k := by
  power_setup b.toBase
  have := size.high
  have := size.darts
  constructor
  · apply b.fits (i:=2*E) _ (by decide)
    closed_cost
  apply Nat.le_of_lt
  apply b.fits (i:=2*E) _ (by decide)
  closed_cost

theorem Space.compact (size : MapSize B n h f) (l : u.p.h ≤ h) :
    u.p.h+Live.cap u < 2^k := by
  have := size.darts
  power_setup b.toBase
  apply Compact.room l
  apply b.fits (i:=4*E) _ (by decide)
  closed_cost

theorem Space.geom (info : TermSize B W Z t y) (range : Power B H (4*E)) :
    Tiny.geometry y.v y.xs.length H t y.R k := by
  power_setup b.toBase
  have := info.count
  have := info.pieces
  have := info.ports
  have := info.range b.toBase
  have c : Power B (Search.Memo.maxEntries (t*t) t y.R) E := by
    unfold Search.Memo.maxEntries Profiles.length
    closed_cost
  refine ⟨b.fits info.count (by decide),Nat.le_of_lt ?_,?_,?_⟩
  · apply b.fits (i:=2*E) _ (by decide)
    closed_cost
  · apply b.fits (i:=2*E) _ (by decide)
    closed_cost
  apply b.fits (i:=32*E) _ (by decide)
  unfold maxTuple pair
  closed_cost

structure Tuning (a : Sizes) (B : Nat) : Prop where
  micro : 0 < a.micro
  steps : 0 < a.steps
  span : a.micro ≤ a.span
  barrier : 0 < a.barrier
  inner : 0 < a.inner
  bands : Power B a.scale.bands (152*Q)
  names : Power B a.R (1434*Q)
  mult : Power B a.steps (152*Q)
  mag : Magnitudes B a

theorem Space.legal (size : MapSize B n h f) (sys : Tuning a B)
    (th : 0 < a.D) {A : Nat} (row : N ≤ h) (count : N ≤ A*a.D) :
    Fits a k h N A := by
  intro m hm t ht
  have e := Nat.le_trans ht row
  refine ⟨sys.micro,sys.steps,sys.span,sys.barrier,sys.inner,th,Nat.le_trans ht count,
    b.fits (size.darts.down e) (by decide),?_,Nat.le_of_lt (b.fits sys.bands (by decide)),
    Nat.le_trans (Nat.mul_le_mul_left _ hm) (b.layout size sys.names).names,?_⟩
  · have := sys.mag.range
    power_setup b.toBase
    apply b.fits (i:=9*E) _ (by decide)
    unfold Reward.span
    closed_cost
  have := sys.mult
  have := size.darts.down hm
  power_setup b.toBase
  apply b.fits (i:=2*E) _ (by decide)
  closed_cost

end Diameter.Analysis
