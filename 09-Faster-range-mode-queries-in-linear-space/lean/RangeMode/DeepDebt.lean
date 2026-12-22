module

public import RangeMode.DeepScatter

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

namespace Sim

def costs (p : Sim) := p.certSize + p.matchSpace
def charges (p : Sim) := 256+p.time (stages p.t) + 4224*p.A
def emit (p : Sim) (X : Book) := append p.certSize (p.cert X) (p.data X)

def recover (p : Sim) (mem : Mem) (i j c m : Nat) (X : Book) (f : Stamp) : Work Vec :=
  let u := p.lookup (view mem p.certSize) i j c m
  Work.charge (248+u.time) (p.repair mem i j c m u.val (X i) (X j) f p.A)

theorem online {p : Sim} {X : Book} {r i j c m : Nat} {mem : Mem}
    (he : p.t = 2^r) (hg : Register p.l p.t) (hx : ∀ a < p.G, Bounded p.D p.l (X a))
    (hm : Agrees p.costs mem (p.emit X))
    (hi : i < p.G) (hj : j < p.G) (hc : c < 2^p.l)
    (hv : m = modAt p.t p.D c (X i) (X j)) (f : Stamp) :
    let a := p.recover mem i j c m X f
    a.val = debits (X i) (X j) c m f p.D ∧ a.time ≤ p.charges := by
  have hl := progress hg (hx i hi) (hx j hj) hc
  have hp := mod_range p.ht p.D c (X i) (X j)
  rw [← hv] at hl hp
  obtain ⟨hb,hs,ht⟩ := lookup_spec he hp.1 hp.2 (right_part hm) hi hj c
  obtain ⟨hd,hu⟩ := repair_spec hx (left_part hm) hi hj hb hs f (Nat.le_refl p.A)
  have ha : 4096*p.t*load (p.A*p.t) c (X i) (X j) m ≤ 4096*p.A := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.le_of_mul_le_mul_left _ p.ht
    rw [← Nat.mul_assoc,Nat.mul_comm p.t p.A]
    exact hl
  exact ⟨funext hd,by dsimp only [recover,Work.charge,charges]; omega⟩

end Sim

end RangeMode.Deep
