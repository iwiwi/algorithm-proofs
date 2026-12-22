module

public import RangeMode.AgGroupRace

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Deep
variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {p : I → Clip.Tile} {j : I → Nat}

structure ClipStats (e : Env I) (p : I → Clip.Tile) : Prop where
  shape : MeetStats e (fun i => (p i).toShape)
  q : MeetStats e (fun i => (p i).q)
  d : Know e (fun i => (p i).d)

theorem ClipStats.pull (h : ClipStats e p) (hf : Refines e g f) :
    ClipStats g (fun i => p (f i)) :=
  ⟨h.shape.pull hf,h.q.pull hf,h.d.pull hf⟩

theorem ClipStats.room (h : ClipStats e p) : Room e := h.shape.room

theorem ClipStats.H (h : ClipStats e p) : Know e (fun i => (p i).H) :=
  (((h.q.level.capSum h.q.r h.room).add
    (h.room.two.capProduct h.d h.room) h.room).exp h.room).know
    (h.shape.little (fun i => (p i).smallH))

theorem ClipStats.t (h : ClipStats e p) : Know e (fun i => (p i).box.t) := h.shape.t
theorem ClipStats.n (h : ClipStats e p) : Know e (fun i => (p i).box.n) := h.shape.n h.d

theorem ClipStats.pages (h : ClipStats e p) : Addr e (fun i => (p i).box.pages) :=
  (h.H.div h.t).capSum h.room.one h.room

theorem ClipStats.a (h : ClipStats e p) : Know e (fun i => (p i).box.q.a) :=
  h.q.a h.d (fun i => Nat.le_succ_of_le (p i).start)

theorem send_le (p : Clip.Tile) : p.box.q.n ≤ p.Z := by
  change 2^p.r*(4*2^p.d*2^(2*p.d)) ≤ 2^p.t
  rw [show (4:Nat)=2^2 by decide,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := p.tall; have := p.large; have := p.start; omega

theorem ClipStats.sendBase (h : ClipStats e p) :
    Addr e (fun i => (p i).box.q.base) :=
  (((Addr.literal h.room 4).mul (h.d.addr.exp h.room) h.room).mul
    ((h.room.two.capProduct h.d h.room).exp h.room) h.room)

theorem ClipStats.width (h : ClipStats e p) :
    Know e (fun i => (p i).box.q.n) :=
  (h.shape.t.addr.mul h.sendBase h.room).know (h.shape.little (fun _ => send_le _))

theorem ClipStats.codes (h : ClipStats e p) : Addr e (fun i => (p i).box.codes) :=
  h.H.addr.mul (format_size (p:=fun i => (p i).box.q) h.room h.a h.t
    (h.q.sent h.d (fun i => Nat.le_succ_of_le (p i).start))) h.room

theorem ClipStats.one (h : ClipStats e p) : Addr e (fun i => (p i).box.one) :=
  h.room.one.addr.add (h.room.one.capSum
    (h.shape.width h.d (fun i => Nat.le_of_lt (p i).before)) h.room) h.room

theorem ClipStats.part (h : ClipStats e p) : Addr e (fun i => (p i).box.widthCodes) :=
  h.codes.mul h.one h.room

theorem ClipStats.line (h : ClipStats e p) : Addr e (fun i => (p i).box.widthRow) :=
  (h.shape.size h.d (fun i => Nat.le_of_lt (p i).before)).mul h.part h.room

theorem ClipStats.count (h : ClipStats e p) (S : I → Deep.Mask) :
    Word e (fun i => (p i).box.count (S i)) := by
  apply h.shape.bound (by decide : 2≤64)
  intro i
  rw [Clip.Panel.count,Clip.Panel.group,Nat.pow_two]
  have hx : (p i).box.H≤(p i).Z := (p i).smallH
  have := Subset.weight_bound (p i).box.H (S i)
  have := Nat.div_le_self (p i).box.H (p i).box.q.n
  have := Nat.div_le_self (Deep.weight (p i).box.H (S i)) (p i).box.q.a
  have := (p i).wide
  have := Nat.mul_le_mul_right (p i).Z (p i).wide
  omega

end RangeMode.AG
