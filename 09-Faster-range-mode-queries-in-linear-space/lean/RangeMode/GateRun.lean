module

public import RangeMode.GateCount

@[expose] public section

namespace RangeMode.Gate
open Probe Packed Thin Digits Deep

namespace Plan

def bulk (p : Plan) (C : Nat) := Family.pool p.b.p C
def area (p : Plan) (C : Nat) := (p.bulk C).costs+p.slots

def index (p : Plan) (C : Nat) (a : Menus) (P : Prefixes) (X : Book) :=
  append (p.bulk C).costs ((p.bulk C).emit X) (p.store a P)

def run (p : Plan) (C : Nat) (pick seeds : Vec) (a : Menus) (P : Prefixes) (mem : Mem)
    (i j c m : Nat) : Work Nat :=
  let u := p.b.source (p.localP a P i j)
  let h := Family.recover p.b.p C pick seeds mem (p.b.anchor i) (p.b.anchor j) c m u.X
    (p.b.stamp u i j m)
  Work.charge (128+32*p.b.num+h.time)
    (p.choose a P (view mem (p.bulk C).costs) i j c m h.val)

def runTime (p : Plan) := 128+32*p.b.num+p.b.p.charges+p.time

def modPick (p : Plan) (P : Prefixes) (g h c : Nat) :=
  modAt p.b.p.t p.b.p.D c (p.b.quotient P g) (p.b.quotient P h)

theorem run_spec {p : Plan} {C i j c m : Nat} {X : Book} {pick seeds : Vec}
    {a : Menus} {P : Prefixes} {mem : Mem}
    (he : p.b.Enabled) (h : p.b.Monotone (p.localP a P i j))
    (ha : p.Valid a) (hij : i ≤ j) (hj : j < p.b.Q)
    (hc : c < 2^p.b.p.l) (hv : m = p.modPick (p.localP a P i j) (p.b.anchor i) (p.b.anchor j) c)
    (hh : Family.Covers p.b.p C pick (p.b.quotient (p.localP a P i j)) X)
    (hx : ∀ g < p.b.p.G, Deep.Bounded (p.bulk C).D p.b.p.l (X g))
    (hz : Family.Seeds p.b.p (p.b.anchor i) (p.b.anchor j) (p.b.quotient (p.localP a P i j)) c m seeds)
    (hm : Agrees (p.area C) mem (p.index C a P X)) :
    let y := p.localP a P i j
    let w := p.run C pick seeds a P mem i j c m
    w.time ≤ p.runTime ∧ w.val < p.b.p.D ∧
      ∀ k < p.b.p.D, p.b.good y i j k →
      p.b.quotient y (p.b.anchor i) k+c = p.b.quotient y (p.b.anchor j) k →
        score y i j k ≤ score y i j w.val := by
  intro y
  let u := p.b.source y
  obtain ⟨r,hr⟩ := he.pow
  have hi := Nat.lt_of_le_of_lt hij hj
  have hp := mod_range p.b.p.ht p.b.p.D c (p.b.quotient y (p.b.anchor i)) (p.b.quotient y (p.b.anchor j))
  change m = modAt _ _ _ (p.b.quotient y (p.b.anchor i)) (p.b.quotient y (p.b.anchor j)) at hv
  rw [← hv] at hp
  obtain ⟨hu,ht⟩ := Family.online hr he.reg (Frame.source_ok h).coarse hx hh hz (left_part hm)
    (Frame.anchor_lt hi) (Frame.anchor_lt hj) hc hv (p.b.stamp u i j m)
  dsimp only [run,Work.charge,runTime]
  rw [hu]
  refine ⟨Nat.add_le_add (Nat.add_le_add_left ht _) (choose_time ..),?_⟩
  rw [choose_eq ha hi hj hp.1 hp.2 (right_part hm)]
  refine ⟨Frame.measure_lt he.pos _ _ _ _ _ _ _ _,?_⟩
  intro k hk hg ht
  have hd : Agrees p.b.prodCells (p.b.prodImage u) (p.b.prodImage u) := fun _ _ => rfl
  exact (Frame.measure_spec (Frame.source_ok h) hi hj hk hp.1 hp.2 hd hg ht
    (Frame.earn_spec h hij hj hp.1 hp.2 c)).2.2

end Plan

end RangeMode.Gate
