module

public import RangeMode.FamilyRepair

@[expose] public section

namespace RangeMode.Family
open Probe Packed Thin Digits Deep

open Deep.Sim

def seedFor (p : Sim) (i j : Nat) (X : Book) (c m : Nat) : Vec :=
  fun w => p.seedAt w (shifted m (c%m) X) (right m X) i j

def Seeds (p : Sim) (i j : Nat) (X : Book) (c m : Nat) (seeds : Vec) :=
  ∀ w ≤ p.t, seeds w = seedFor p i j X c m w

def lookup (p : Sim) (C : Nat) (pick seeds : Vec) (img : Mem) (i j c m : Nat) :=
  let w := (pool p C).space (stages p.t)
  let a := view img (m*(2^p.t*w))
  matchAll p C pick seeds i j (stages p.t) (view a (c%m*w))

theorem lookup_spec {p : Sim} {r m i j C : Nat} {X X' : Book} {pick seeds : Vec} {c : Nat} {img : Mem}
    (he : p.t = 2^r) (hl : 0 < m) (hu : m < 2^p.t)
    (h : Covers p C pick X X')
    (hz : Seeds p i j X c m seeds)
    (hm : Agrees (pool p C).matchSpace img ((pool p C).data X')) (hi : i < p.G) (hj : j < p.G) :
    let u := lookup p C pick seeds img i j c m
    (∀ k < p.A, u.val k < 2^p.t) ∧ p.Modular (X i) (X j) u.val c m ∧
      u.time ≤ p.time (stages p.t) := by
  have hx : p.Fits (shifted m (c%m) X) :=
    fun _ _ _ _ => Nat.lt_trans (Nat.mod_lt _ hl) hu
  have hy : p.Fits (right m X) :=
    fun _ _ _ _ => Nat.lt_trans (Nat.mod_lt _ hl) hu
  have hx' : (pool p C).Fits (shifted m (c%m) X') :=
    fun _ _ _ _ => Nat.lt_trans (Nat.mod_lt _ hl) hu
  have hy' : (pool p C).Fits (right m X') :=
    fun _ _ _ _ => Nat.lt_trans (Nat.mod_lt _ hl) hu
  have hsx : Covers p C pick (shifted m (c%m) X) (shifted m (c%m) X') :=
    ⟨h.small,fun a ha r hr k hk => by rw [shifted,shifted,h.equal _ ha _ hr _ hk]⟩
  have hsy : Covers p C pick (right m X) (right m X') :=
    ⟨h.small,fun a ha r hr k hk => by rw [right,right,h.equal _ ha _ hr _ hk]⟩
  have hv := pack_at (pack_at hm hu) (Nat.lt_trans (Nat.mod_lt c hl) hu)
  obtain ⟨hb,hs,ht⟩ := match_ok (stages_safe he) (stages_head _) hx hy hx' hy' hsx hsy hz hv hi hj
  refine ⟨hb,?_,ht⟩
  intro k hk a ha
  simpa only [lookup,shifted,← Nat.add_mod,right] using! hs k hk a ha

def recover (p : Sim) (C : Nat) (pick seeds : Vec) (mem : Mem) (i j c m : Nat) (X : Book) (f : Stamp) : Work Vec :=
  let u := lookup p C pick seeds (view mem (pool p C).certSize) i j c m
  Work.charge (248+u.time) (repair p C pick mem i j c m u.val (X i) (X j) f p.A)

theorem online {p : Sim} {X X' : Book} {C : Nat} {pick seeds : Vec} {r i j c m : Nat} {mem : Mem}
    (he : p.t = 2^r) (hg : Register p.l p.t) (hx : ∀ a < p.G, Bounded p.D p.l (X a))
    (hx' : ∀ a < p.G, Bounded (pool p C).D p.l (X' a)) (h : Covers p C pick X X')
    (hz : Seeds p i j X c m seeds)
    (hm : Agrees (pool p C).costs mem ((pool p C).emit X'))
    (hi : i < p.G) (hj : j < p.G) (hc : c < 2^p.l)
    (hv : m = modAt p.t p.D c (X i) (X j)) (f : Stamp) :
    let a := recover p C pick seeds mem i j c m X f
    a.val = debits (X i) (X j) c m f p.D ∧ a.time ≤ p.charges := by
  have hl := progress hg (hx i hi) (hx j hj) hc
  have hp := mod_range p.ht p.D c (X i) (X j)
  rw [← hv] at hl hp
  obtain ⟨hb,hs,ht⟩ := lookup_spec he hp.1 hp.2 h hz (right_part hm) hi hj
  obtain ⟨hd,hu⟩ := repair_spec hx' h (left_part hm) hi hj hb hs f (Nat.le_refl p.A)
  have ha : 4096*p.t*load (p.A*p.t) c (X i) (X j) m ≤ 4096*p.A := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.le_of_mul_le_mul_left _ p.ht
    rw [← Nat.mul_assoc,Nat.mul_comm p.t p.A]
    exact hl
  exact ⟨funext hd,by dsimp only [recover,Work.charge,charges]; omega⟩

end RangeMode.Family
