module

public import RangeMode.DeepProducts

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

namespace Frame

theorem group_lt {b : Frame} {a : Nat} (ha : a < b.num) : b.group a < b.groups := by
  rw [group,Nat.div_lt_iff_lt_mul b.hr,Nat.div_lt_iff_lt_mul b.hr,Nat.div_lt_iff_lt_mul b.zp]
  exact ha

theorem blip_spec (b : Frame) (u : Source) (i j c m a : Nat) :
    Witness.Found b.E (fun h => b.validKey u i j m c a (pair b.E (b.group a) h))
      (b.blip u i j c m a).val :=
  Witness.scan_spec (f := fun h =>
    ⟨b.validKey u i j m c a (pair b.E (b.group a) h),prodTime⟩) (fun _ _ => Iff.rfl)

theorem measure_lt {b : Frame} (hd : 0 < b.p.D) (u : Source) (mem : Mem) (i j c m : Nat)
    (debt utility : Vec) : (b.measure u mem i j c m debt utility).val < b.p.D := by
  have hg := Nat.pos_of_mul_pos_right (b.split ▸ hd : 0 < b.groups*b.E)
  have hn : 0 < b.num := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg b.hr) b.hr) b.zp
  let a := b.best u mem i j c m debt utility
  have ha : a < b.num := (Directory.champion_spec hn _).1
  have hv := b.blip_spec u i j c m a
  change ((b.blip u i j c m a).val.map (pair b.E (b.group a))).getD 0 < _
  cases he : (b.blip u i j c m a).val with
  | none => exact hd
  | some h =>
    rw [he,Witness.Found] at hv
    exact Nat.lt_of_lt_of_eq (pair_lt (group_lt ha) hv.1) b.split

theorem measure_spec {b : Frame} {u : Source} {mem : Mem} {i j c m k : Nat}
    (hf : b.Fits u) (hi : i < b.Q) (hj : j < b.Q) (hk : k < b.p.D)
    (hp : 0 < m) (hm : m < b.Z) (hmem : Agrees b.prodCells mem (b.prodImage u))
    (h : b.viable u i j k) (he : u.X (b.anchor i) k+c = u.X (b.anchor j) k)
    {utility gain : Vec}
    (hu : ∀ a < b.num, ∀ z < b.p.D, b.validKey u i j m c a z → gain z = utility a) :
    let r := (b.measure u mem i j c m (b.bill u i j c m) utility).val
    b.viable u i j r ∧ u.X (b.anchor i) r+c = u.X (b.anchor j) r ∧ gain k ≤ gain r := by
  obtain ⟨a,ha,hs⟩ := stamp_bound hf hi hj hk hp hm h
  have ht : b.validKey u i j m c a k := decide_eq_true ⟨hs,he⟩
  let q := b.best u mem i j c m (b.bill u i j c m) utility
  obtain ⟨hq,hv,z,hz,hh⟩ := eligible hf hi hj hk hp hm hmem ha ht utility
  have hb : z/b.E = b.group q :=
    ((stamp_spec hf hi hj hz hp hm q).mp (of_decide_eq_true hh).1).2.1
  have ha' := b.blip_spec u i j c m q
  let w := ((b.blip u i j c m q).val.map (pair b.E (b.group q))).getD 0
  have hw : w < b.p.D := measure_lt (Nat.zero_lt_of_lt hk) _ _ _ _ _ _ _ _
  have hh' : b.validKey u i j m c q w := by
    unfold w
    cases e : (b.blip u i j c m q).val with
    | none =>
      rw [e,Witness.Found] at ha'
      exact False.elim (ha' (z%b.E) (Nat.mod_lt _ b.he) (by rw [← hb,Rule.pair_eta]; exact hh))
    | some h =>
      rw [e,Witness.Found] at ha'
      exact ha'.2
  obtain ⟨hd,he'⟩ := of_decide_eq_true hh'
  have hh'' : gain k ≤ gain w := by rw [hu _ ha k hk ht,hu q hq w hw hh']; exact hv
  exact ⟨((stamp_spec hf hi hj hw hp hm q).mp hd).1,he',hh''⟩

/-- Recover corrected counts in query workspace and use them in the
one-group witness scan. The raw inputs themselves are read-only. -/
def selectCells (b : Frame) := b.p.costs+b.prodCells
def selectImage (b : Frame) (u : Source) :=
  append b.p.costs (b.p.emit u.X) (b.prodImage u)
def selectTime (b : Frame) := 128+32*b.num+b.p.charges+b.billingTime

def run (b : Frame) (u : Source) (mem : Mem) (i j c m : Nat) (utility : Vec) :=
  let h := b.p.recover mem (b.anchor i) (b.anchor j) c m u.X (b.stamp u i j m)
  Work.charge (128+32*b.num+h.time)
    (b.measure u (view mem b.p.costs) i j c m h.val utility)

theorem run_spec {b : Frame} {u : Source} {mem : Mem} {i j c m r : Nat}
    (he : b.p.t = 2^r) (hg : Register b.p.l b.p.t) (hd : 0 < b.p.D)
    (hf : b.Fits u) (hi : i < b.Q) (hj : j < b.Q)
    (hc : c < 2^b.p.l)
    (hv : m = modAt b.p.t b.p.D c (u.X (b.anchor i)) (u.X (b.anchor j)))
    (hm : Agrees b.selectCells mem (b.selectImage u)) {utility gain : Vec}
    (hu : ∀ a < b.num, ∀ z < b.p.D, b.validKey u i j m c a z → gain z = utility a) :
    let w := b.run u mem i j c m utility
    w.time ≤ b.selectTime ∧ w.val < b.p.D ∧
      ∀ k < b.p.D, b.viable u i j k →
      u.X (b.anchor i) k+c = u.X (b.anchor j) k → gain k ≤ gain w.val := by
  have hp := mod_range b.p.ht b.p.D c (u.X (b.anchor i)) (u.X (b.anchor j))
  rw [← hv] at hp
  obtain ⟨ha,ht⟩ := Sim.online he hg hf.coarse (left_part hm)
    (anchor_lt hi) (anchor_lt hj) hc hv (b.stamp u i j m)
  dsimp only [run,Work.charge,selectTime]
  rw [ha]
  refine ⟨Nat.add_le_add (Nat.add_le_add_left ht _) (measure_time _ _ _ _ _ _ _ _ _),
    measure_lt hd _ _ _ _ _ _ _ _,?_⟩
  intro k hk hx hy
  exact (measure_spec hf hi hj hk hp.1 hp.2 (right_part hm) hx hy hu).2.2

end Frame

end RangeMode.Deep
