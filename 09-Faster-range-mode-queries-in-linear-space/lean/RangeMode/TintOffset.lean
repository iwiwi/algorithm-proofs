module

public import RangeMode.TintMix

@[expose] public section

namespace RangeMode.Tint
open Probe Packed Thin Digits Deep Fringe Ladder Meet Clip Sweep

/-- Padding in the local list uses the sentinel slot at the
first coordinate of the next section. Include its modulus. -/
def modWord (m : Vec) (i : Nat) := m i*m (i+1)
def rad (p : Kit) := p.base*p.base
def extended (p : Kit) := rad p*p.big
def opposite (p : Kit) (m : Vec) (T : Mask) (Y : Vec) :=
  pack p.big fun c => p.first T (label p m Y c)

theorem slot_index (p : Kit) (T : Mask) (i j : Nat) :
    p.place T i j/p.width = i ∨ p.place T i j/p.width = i+1 := by
  have ht : p.slot T i j ≤ p.width := Subset.nth_le ..
  rcases Nat.eq_or_lt_of_le ht with he|he
  · right
    rw [Bundle.place,he,← Nat.succ_mul,Nat.mul_div_cancel _ (show 0 < p.width from Nat.pow_pos p.tp)]
  · exact Or.inl (pair_fst he i)

theorem label_mod (p : Kit) (m Y : Vec) (T : Mask) (i j c : Nat) :
    label p m Y (c%modWord m i) (p.place T i j) = label p m Y c (p.place T i j) := by
  have hh : m (p.place T i j/p.width) ∣ modWord m i := by
    rcases slot_index p T i j with hx|hx
    · rw [hx]; exact Nat.dvd_mul_right ..
    rw [hx]; exact Nat.dvd_mul_left ..
  rw [label,label,Nat.add_mod,Nat.mod_mod_of_dvd c hh,← Nat.add_mod]

theorem bins_mod (p : Kit) (m Y : Vec) (T : Mask) (i c : Nat) :
    p.bins T (label p m Y (c%modWord m i)) i = p.bins T (label p m Y c) i := by
  have hh := label_mod p m Y T i
  simp only [Bundle.bins,hh]

theorem mod_lt {p : Kit} {m : Vec} (h : Legal p m) (c i : Nat) :
    c%modWord m i < rad p :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.mul_pos (h _).1 (h _).1))
    (Nat.mul_le_mul (Nat.le_of_lt (h _).2) (Nat.le_of_lt (h _).2))

def switched (p : Kit) (bank mods : Mem) (c : Nat) : Mem :=
  pack p.z.store fun i =>
    let v := c%(mods i).toNat
    view (view bank (v*p.big)) (i*p.z.store)

theorem switched_ok {p : Kit} {bank mods : Mem} {m Y : Vec} {T : Mask}
    (h : Legal p m) (hb : Agrees (extended p) bank (opposite p m T Y))
    (hm : Agrees p.groups mods (fun i => modWord m i)) (c : Nat) :
    Agrees p.big (switched p bank mods c) (p.first T (label p m Y c)) := by
  intro k hk
  have hp : 0 < p.z.store := by
    unfold Clip.Index.store Atlas.words; omega
  let i := k/p.z.store
  have hi : i < p.groups := (Nat.div_lt_iff_lt_mul hp).mpr hk
  have hh := pack_at hb (mod_lt h c i)
  unfold Kit.big Kit.first Kit.table at hh
  have hl := pack_at hh hi
  rw [bins_mod] at hl
  change view (view bank (c%(mods i).toNat*p.big)) (i*p.z.store) (k%p.z.store) = _
  rw [hm _ hi,Int.toNat_natCast]
  exact hl _ (Nat.mod_lt _ hp)

end RangeMode.Tint
