module

public import RangeMode.MeetExtend

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Shape

def send (p : Shape) (i : Nat) : Sift.Format where
  t := p.t
  base := 4*2^i*2^(2*i)
  a := p.a i
  ht := p.tp
  hb := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  ha := (p.shape i).ha
  slots := (p.shape i).slots

def field (p : Shape) (i c j : Nat) : Int := (p.shape i).elem c j
def ix (p : Shape) (i c j : Nat) := Dense.atRank (p.a i) (p.field i c) j
def atSlot (p : Shape) (i g c j : Nat) :=
  g*(p.shape i).n + (p.shape i).elem c j

def offset (p : Shape) (s : Nat) (x : Vec) (i g c j : Nat) :=
  p.image s x i (p.atSlot i g c (p.ix i c j)) - p.image s x i (g*(p.shape i).n) + j

def seq (p : Shape) (s : Nat) (x : Vec) (i g c : Nat) :=
  (List.range (p.a i)).map (p.offset s x i g c)

theorem slot_bound (p : Shape) (i c j : Nat) :
    (p.shape i).elem c j < 3*(p.t*2^i) := by
  let q := p.shape i
  change q.elem c j < 3*(q.t*q.base)
  have ht := Nat.mul_le_mul_right q.base
    (Contour.selectVal_bound q.t (c/q.low%q.masks) j)
  have hh : lane q.base (c%q.low) j < q.base := Nat.mod_lt _ q.hb
  have := Nat.le_mul_of_pos_left q.base q.ht
  rw [Nat.mul_assoc] at ht
  rw [Sift.Format.elem]; omega

theorem offset_bound {p : Shape} {i j : Nat} (s : Nat) (x : Vec)
    (g c : Nat) (hj : j < p.a i) : p.offset s x i g c j < (p.send i).n := by
  have hh := close (p := p) (s := s) (x := x) (i := i)
    (j := p.atSlot i g c (p.ix i c j)) (l := g*(p.shape i).n)
  rw [atSlot,Nat.add_sub_cancel_left] at hh
  have ht := Nat.mul_le_mul_right (2^(2*i))
    (Nat.le_of_lt (p.slot_bound i c (p.ix i c j)))
  have hu : j < p.t := Nat.lt_of_lt_of_le hj (p.shape i).slots
  have hr := Nat.le_mul_of_pos_right p.t
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := i)) (Nat.pow_pos (by decide : 0 < 2) (n := 2*i)))
  change _ < p.t*(4*2^i*2^(2*i))
  rw [show p.t*(4*2^i*2^(2*i))=4*(p.t*(2^i*2^(2*i))) by ac_rfl]
  rw [Nat.mul_assoc,Nat.mul_assoc] at ht
  unfold offset atSlot
  omega

theorem seq_range (p : Shape) (s : Nat) (x : Vec) (i g c : Nat) :
    Sift.Range (p.send i).n (p.seq s x i g c) := by
  constructor
  · apply List.pairwise_iff_getElem.mpr
    intro j l hj hl h
    have hl' : l < p.a i := by simpa [seq] using hl
    have hm := Dense.monotone (p.field i c) h hl'
    change ((p.shape i).elem c (p.ix i c j) : Int) ≤ (p.shape i).elem c (p.ix i c l) at hm
    have hk := ordered (p := p) (s := s) (x := x) (i := i)
      (Nat.add_le_add_left (Int.ofNat_le.mp hm) (g*(p.shape i).n))
    simp only [seq,List.getElem_map,List.getElem_range,offset,atSlot]
    omega
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    exact offset_bound s x g c (List.mem_range.mp hj)

end Shape

end RangeMode.Meet
