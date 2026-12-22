module

public import RangeMode.DeepAnchor

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

namespace Frame

def target (b : Frame) (P : Prefixes) (g h z : Nat) := b.center P g h-z

def line (b : Frame) (P : Prefixes) (g h z : Nat) : Mem :=
  let c := b.target P g h z
  fun r => if r = 0 then c else modAt b.p.t b.p.D c (b.quotient P g) (b.quotient P h)

def brief (b : Frame) := b.p.G*(b.p.G*(4*2))
def directory (b : Frame) (P : Prefixes) : Mem :=
  pack (b.p.G*(4*2)) fun g => pack (4*2) fun h => pack 2 (b.line P g h)

def windowCells (b : Frame) := b.brief+b.selectCells
def windowImage (b : Frame) (P : Prefixes) :=
  append b.brief (b.directory P) (b.selectImage (b.source P))

def earn (b : Frame) (c : Nat) : Vec := fun a => b.M*c+b.rightV a-b.leftV a

def pick (b : Frame) (P : Prefixes) (mem : Mem) (i j z : Nat) : Work Nat :=
  let a := view mem (b.anchor i*(b.p.G*(4*2)))
  let d := view (view a (b.anchor j*(4*2))) (z*2)
  let c := (d 0).toNat
  Work.charge 64 (b.run (b.source P) (view mem b.brief) i j c (d 1).toNat (b.earn c))

theorem earn_spec {b : Frame} {P : Prefixes} {i j m : Nat}
    (h : b.Monotone P) (hij : i ≤ j) (hj : j < b.Q)
    (hp : 0 < m) (hm : m < b.Z) (c : Nat) :
    ∀ a < b.num, ∀ k < b.p.D, b.validKey (b.source P) i j m c a k →
      score P i j k = b.earn c a := by
  intro a _ k hk ha
  obtain ⟨ht,he⟩ := of_decide_eq_true ha
  obtain ⟨hv,_,hs,hd,_⟩ := (stamp_spec (source_ok h) (Nat.lt_of_le_of_lt hij hj)
    hj hk hp hm a).mp ht
  have hx := (value_good h hk hij hv he).1
  change b.fine P i k = b.leftV a at hs
  change b.fine P j k = b.rightV a at hd
  unfold earn; omega

structure Enabled (b : Frame) : Prop where
  pow : ∃ r, b.p.t = 2^r
  reg : Register b.p.l b.p.t
  pos : 0 < b.p.D

theorem pick_spec {b : Frame} {P : Prefixes} {i j z : Nat} {mem : Mem}
    (he : b.Enabled) (h : b.Monotone P) (hij : i ≤ j) (hj : j < b.Q)
    (hm : Agrees b.windowCells mem (b.windowImage P)) (hz : z < 4) :
    let v := b.pick P mem i j z
    v.time ≤ 64+b.selectTime ∧ v.val < b.p.D ∧
      ∀ k < b.p.D, b.good P i j k →
      b.coarsePair P i j k = b.target P (b.anchor i) (b.anchor j) z →
      score P i j k ≤ score P i j v.val := by
  let g := b.anchor i
  let f := b.anchor j
  have hi := Nat.lt_of_le_of_lt hij hj
  have ha := pack_at (pack_at (pack_at (left_part hm) (anchor_lt hi)) (anchor_lt hj)) hz
  let c := b.target P g f z
  have hc : c < 2^b.p.l :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (center_lt h he.pos _ _)
  obtain ⟨r,hr⟩ := he.pow
  have hp := mod_range b.p.ht b.p.D c (b.quotient P g) (b.quotient P f)
  obtain ⟨ht,hk,hu⟩ := run_spec hr he.reg he.pos (source_ok h) hi hj hc rfl
    (right_part hm) (earn_spec h hij hj hp.1 hp.2 c)
  simp only [pick,Work.charge,ha 0 (by decide),ha 1 (by decide),
    line,ite_true,ite_eq_right (by decide : ¬(1:Nat) = 0),Int.toNat_natCast]
  refine ⟨Nat.add_le_add_left ht _,hk,?_⟩
  intro k h' hv ha'
  apply hu k h' hv
  have hx := coarse_good h h' hij hv
  rw [ha'] at hx
  exact hx

theorem try_four {b : Frame} {P : Prefixes} {i j k : Nat} {mem : Mem}
    (he : b.Enabled) (h : b.Monotone P) (hij : i ≤ j) (hj : j < b.Q)
    (hm : Agrees b.windowCells mem (b.windowImage P)) (hk : k < b.p.D)
    (hv : b.good P i j k) (ht : ∀ z < b.p.D, score P i j z ≤ score P i j k) :
    ∃ z < 4, score P i j k ≤ score P i j (b.pick P mem i j z).val := by
  let c := b.center P (b.anchor i) (b.anchor j)
  let a := b.coarsePair P i j k
  have hu : a ≤ c :=
    (Directory.champion_spec he.pos (b.coarse P (b.anchor i) (b.anchor j))).2 _ hk
  have hl : ¬a+4 ≤ c := by
    intro hf
    obtain ⟨z,hz,hh⟩ := far_loses h hk hij hv hf
    exact Nat.not_le_of_gt hh (ht _ hz)
  have hh : c-a < 4 := by omega
  exact ⟨_,hh,(pick_spec he h hij hj hm hh).2.2 k hk hv
    (show a = c-(c-a) by omega)⟩

end Frame

end RangeMode.Deep
