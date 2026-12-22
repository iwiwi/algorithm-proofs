module
public import Planar.HIntern

@[expose] public section

namespace Planar.SCPU.Heap
open Cell

namespace Store
variable (s : Store) (K i : Nat)

end Store

variable {K i : Nat} {s : Store} {p : Names} {x : Cell}

theorem Ptr.zero (v : Ptr p i x) (b : Valid K s p) : i = 0 ↔ x = nil :=
  ⟨fun w => b.one x nil v.1 (.inl rfl) (v.2.symm.trans (w.trans b.null.symm)),
   fun w => by rw [v.2,w,b.null]⟩
theorem Ptr.empty (v : Ptr p i x) (b : Valid K s p) : decide (i = 0) = x.nilp := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,v.zero b]
  cases x <;> simp [nilp]
theorem Ptr.record (v : Ptr p i x) (b : Valid K s p) : s.record i = x.pairp := by
  rw [Store.record,v.slot b]
  cases x with
  | nil | pair => rfl
  | atom z => simp [Names.node,material,tag,digit,pairp];split <;> simp
theorem Ptr.left (v : Ptr p i x) (b : Valid K s p) : Ptr p (s.left i) x.head := by
  rw [Store.left,v.record b,v.slot b]
  cases x with
  | nil | atom => exact ofNil b
  | pair => exact ofMem (v.1.edges b.closed).1
theorem Ptr.right (v : Ptr p i x) (b : Valid K s p) : Ptr p (s.right i) x.tail := by
  rw [Store.right,v.record b,v.slot b]
  cases x with
  | nil | atom => exact ofNil b
  | pair => exact ofMem (v.1.edges b.closed).2

theorem Ptr.readable (v : Ptr p i x) (b : Valid K s p) : Readable K s i :=
  ⟨v.addr b,by rw [v.read b];exact (v.scan b).2⟩

theorem Ptr.calc (v : Ptr p i x) (b : Valid K s p) (c : Calc) :
    s.scalar K i (.math c) = c.out x.head.value x.tail.value := by
  rw [Store.scalar,Store.a,Store.b,(v.left b).read b,(v.right b).read b]

theorem Ptr.price (v : Ptr p i x) (b : Valid K s p) (f : Op) :
    s.fee K i f = f.price x := by
  cases f with
  | math c => rw [Store.fee,v.calc b,Store.a,Store.b,(v.left b).read b,(v.right b).read b];rfl
  | _ => rfl

theorem bit_size (a : Bool) : (bit a).weight ≤ 2 := by
  cases a with
  | false => exact Nat.zero_le _
  | true => change Nat.log2 1 + 2 ≤ 2;rw [Nat.log2_def,ite_eq_right (by decide)];decide

theorem Store.scalar_size (s : Store) (K i : Nat) (f : Op) :
    3*(s.scalar K i f).weight ≤ 6*s.fee K i f := by
  cases f with
  | math c =>
    rw [fee]
    have d (z : Nat) : z ≤ z^2 := by
      rw [Nat.pow_two];cases z with
      | zero => exact Nat.zero_le _
      | succ a => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have := d (bits (s.a K i) + bits (s.b K i) + (s.scalar K i (.math c)).weight)
    omega
  | empty => simp only [scalar,fee];have := bit_size (decide (i=0));omega
  | record => simp only [scalar,fee];have := bit_size (s.record i);omega
  | literal z => rw [scalar,fee,weight];omega
  | _ => exact Nat.zero_le _

theorem Room.act (v : Ptr p i x) (f : Op) (h : Room K s p (6*f.price x)) :
    Builds K s p (6*f.price x) (s.act K i f) (f.out x) ∧ SafeAct K s i f := by
  have b := h.1
  have d := s.scalar_size K i f
  rw [v.price b f] at d
  obtain ⟨a,q⟩ := (h.less d).embed
  refine ⟨?_,h.fits,v.addr b,(v.left b).readable b,(v.right b).readable b,q,s.scalar_size K i f⟩
  have r := a.atMost d
  cases f with
  | keep => exact Builds.keep b v _
  | left => exact Builds.keep b (v.left b) _
  | right => exact Builds.keep b (v.right b) _
  | null | literal => exact r
  | math c => simp only [Store.act,Op.out,v.calc b c] at r ⊢;exact r
  | empty =>
    simp only [Store.act,Store.scalar,v.empty b]
    rw [Store.scalar,v.empty b] at r;exact r
  | record =>
    simp only [Store.act,Store.scalar,v.record b]
    rw [Store.scalar,v.record b] at r;exact r

end Planar.SCPU.Heap
