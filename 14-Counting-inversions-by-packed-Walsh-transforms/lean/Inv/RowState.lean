module

public import Inv.Scan

@[expose] public section
namespace Inv.RAM

/-- One scalar accumulator and the two child lengths, stored in bank 1. -/
structure Splitting (q : Scale) (a base c t : Nat) (m : Heap) (xs : List Nat) : Prop where
  answer : m 1 0 = t + toll a xs
  left : m 1 1 = (low a xs).length
  right : m 1 2 = (high a xs).length
  lo : Holds q.R q.L (m 3) base (low a xs)
  hi : Holds q.R q.L (m 3) (base+4*c) (upper a xs)

/-- Child buffers of capacity c each. All actual positions used lie below base+8c. -/
structure Area (q : Scale) (base c : Nat) : Prop where
  pos : 0 < c
  length : 2*c ≤ q.N
  inside : base+8*c ≤ 4*q.N

/-- A completed partial row fits in both child buffers. -/
structure Portion (q : Scale) (a c : Nat) (xs : List Nat) : Prop where
  digits : Digits q.R xs
  left : (low a xs).length ≤ c
  right : (high a xs).length ≤ c

/-- Parameters passed to the binary split of one parent. -/
structure RowArgs (q : Scale) (a base c : Nat) (r : Tape) : Prop extends Config q r where
  threshold : r 14 = a
  size : r 15 = 2*c
  left : r 17 = base
  right : r 18 = base+4*c

variable {q : Scale} {m v u : Heap} {r : Tape} {a t c base j k : Nat}
  {xs ys zs : List Nat}

theorem Portion.take (h : Portion q a c xs) (k : Nat) : Portion q a c (xs.take k) := by
  have he := h.left
  have hf := h.right
  have ha := low_append a (xs.take k) (xs.drop k)
  have hb := high_append a (xs.take k) (xs.drop k)
  rw [List.take_append_drop] at ha hb
  rw [ha, List.length_append] at he
  rw [hb, List.length_append] at hf
  exact ⟨h.digits.take k, by omega, by omega⟩

theorem Portion.len (h : Portion q a c xs) : xs.length ≤ 2*c := by
  have := length_split a xs
  have := h.left
  have := h.right
  omega

theorem RowArgs.extendAt (h : RowArgs q a base c r) (i x : Nat) (hi : 18 < i) :
    RowArgs q a base c (put r i x) :=
  ⟨h.toConfig.extend i x (by omega), (put_ne (by omega)).trans h.threshold,
   (put_ne (by omega)).trans h.size, (put_ne (by omega)).trans h.left,
   (put_ne (by omega)).trans h.right⟩

theorem Area.left (h : Area q base c) : base+c+1 < q.s := by
  have := h.inside; have := h.pos; unfold Scale.s; omega

theorem Area.right (h : Area q base c) : base+4*c+c+1 < q.s := by
  have := h.inside; have := h.pos; unfold Scale.s; omega

theorem Area.read (h : Area q base c) : base+2*c < q.s := by
  have := h.inside; have := h.pos; unfold Scale.s; omega

theorem Area.nl (h : Area q base c) : c ≤ q.N := by have := h.length; omega

theorem Region.trans {lo hi : Nat} (h : Region m u lo hi) (g : Region u v lo hi) :
    Region m v lo hi := fun i hi' => (g i hi').trans (h i hi')

/-- The two append operations for a lookup and the three accumulator writes. -/
def addPacket (q : Scale) (a base c t : Nat) (m : Heap) (xs ys : List Nat) : Heap :=
  let n1 := pushed q m base (low a xs).length (pack q.R (low a ys))
  let n2 := pushed q n1 (base+4*c) (upper a xs).length (pack q.R (upper a ys))
  let n3 := wr n2 1 0 (t+toll a xs + toll a ys + (high a xs).length * (low a ys).length)
  let n4 := wr n3 1 1 ((low a xs).length + (low a ys).length)
  wr n4 1 2 ((high a xs).length + (high a ys).length)

@[simp] theorem other_addPacket {b : Bank} (h : b ≠ 1) (g : b ≠ 3) :
    addPacket q a base c t m xs ys b = m b := by
  simp [addPacket,h,g]

theorem addPacket_table (ht : Table q m) : Table q (addPacket q a base c t m xs ys) := by
  apply ht.keep
  intro b hb _
  exact other_addPacket (by intro he; subst b; exact (by decide : ¬5 ≤ (1:Bank).val) hb)
    (by intro he; subst b; exact (by decide : ¬5 ≤ (3:Bank).val) hb)

theorem addPacket_region (ar : Area q base c) (hp : Portion q a c xs) :
    Region m (addPacket q a base c t m xs ys) base (base+8*c) := by
  have := ar.pos
  have := hp.left
  have := hp.right
  intro i hi
  simp only [addPacket, wr_other (show (3:Bank) ≠ 1 by decide), upper_length]
  rw [pushed_away (by omega), pushed_away (by omega)]

theorem addPacket_correct (ar : Area q base c) (hp : Portion q a c xs) (hd : Digits q.R ys)
    (hl : ys.length ≤ q.L) (hf : Portion q a c (xs ++ ys))
    (h : Splitting q a base c t m xs) :
    Splitting q a base c t (addPacket q a base c t m xs ys) (xs ++ ys) := by
  have hlen := length_split a ys
  have hl0 := hp.left
  have hr0 := hp.right
  have hl1 := hf.left
  have hh := ar.pos
  let m1 := pushed q m base (low a xs).length (pack q.R (low a ys))
  have hh0 : Holds q.R q.L (m1 3) (base+4*c) (upper a xs) := by
    apply h.hi.congr q.lpos
    intro i _
    apply pushed_away
    omega
  have hm := pushed_holds h.lo (hp.digits.low a) (hd.low a) (by omega)
  have hn := pushed_holds hh0 (hp.digits.upper a) (hd.upper a) (by rw [upper_length]; omega)
  constructor
  · simp +decide [addPacket,toll_append,Nat.add_assoc]
  · simp +decide [addPacket]
  · simp +decide [addPacket]
  · simp only [addPacket,wr_other (show (3:Bank) ≠ 1 by decide),low_append]
    apply hm.congr q.lpos
    intro i hi
    rw [low_append] at hl1
    apply pushed_away
    omega
  · simp only [addPacket,wr_other (show (3:Bank) ≠ 1 by decide),upper_append]
    exact hn

end Inv.RAM
