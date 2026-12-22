module

public import RangeMode.AgGainMarks

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe
open Sweep (Pool)

def slots (a : Band.Params) := a.t^16+1

theorem slots_Z (a : Band.Params) : slots a≤a.Z^3 := by
  have hh := Nat.le_trans (Nat.le_mul_of_pos_right _ a.tp) a.small8
  have ht : a.t^16≤a.Z^2 := by rw [show a.t^16=a.t^8*a.t^8 from Nat.pow_add _ 8 8,Nat.pow_two]
                               exact Nat.mul_le_mul hh hh
  have hv := factorZ a ht
  unfold slots
  exact Nat.le_trans (by omega) hv

theorem slotN (a : Band.Params) : slots a≤a.N := Nat.le_trans (slots_Z _) (powerN _ (by decide))

theorem cap_pos (a : Band.Params) : 0<a.t^16 := Nat.pow_pos a.tp

theorem slots_pos (a : Band.Params) : 0<slots a := Nat.succ_pos _

def onGraph (p : Pool) (j : Nat) := p.graph (p.step j)
def marksTape (p : Pool) (j : Nat) :=
  pack p.G (fun x => niceTape (p.test (p.step j) x))

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {p : I → Pool} {j x y k n : I → Nat}

theorem Scalars.cap (h : Scalars e a) : Know e (fun i => (a i).t^16) :=
  (h.t.addr.powNat h.room 16).know (h.nat (fun _ =>
    Nat.le_trans (Nat.le_succ _) (slotN _)))

theorem Scalars.slots (h : Scalars e a) : Know e (fun i => AG.slots (a i)) :=
  h.cap.add h.room.one (h.nat (fun _ => slotN _))

structure PoolShape (e : Env I) (a : I → Band.Params) (p : I → Pool) : Prop
    extends Scalars e a where
  widthG : ∀ i, (p i).G=(a i).G
  capEq : ∀ i, (p i).P=(a i).t^16

theorem PoolShape.pull (h : PoolShape e a p) (hf : Refines e g f) :
    PoolShape g (fun i => a (f i)) (fun i => p (f i)) :=
  ⟨h.toScalars.pull hf,fun _ => h.widthG _,fun _ => h.capEq _⟩

theorem PoolShape.columns (h : PoolShape e a p) : Know e (fun i => (p i).G) :=
  h.G.congr (fun i => (h.widthG i).symm)

theorem PoolShape.capacity (h : PoolShape e a p) : Know e (fun i => (p i).P) :=
  h.cap.congr (fun i => (h.capEq i).symm)

theorem PoolShape.capacity_pos (h : PoolShape e a p) (i : I) : 0<(p i).P := by
  rw [h.capEq]; exact cap_pos _

theorem PoolShape.lastSlot (h : PoolShape e a p) : Know e (fun i => (p i).P+1) :=
  h.slots.congr (fun i => by rw [h.capEq]; rfl)

structure Marked (e : Env I) (a : I → Band.Params) (p : I → Pool) (j : I → Nat) : Prop
    extends PoolShape e a p where
  marks : Cached e (fun i => (p i).G*(p i).G) (fun i => marksTape (p i) (j i))

theorem Marked.pull (h : Marked e a p j) (hf : Refines e g f) :
    Marked g (fun i => a (f i)) (fun i => p (f i)) (fun i => j (f i)) :=
  ⟨h.toPoolShape.pull hf,h.marks.pull hf⟩

theorem Marked.edge (h : Marked e a p j) (hx : Know e x) (hi : ∀ i, x i<(p i).G)
    (hy : Know e y) (hl : ∀ i, y i<(p i).G) :
    Flag e (fun i => (onGraph (p i) (j i)).edge (x i) (y i) 0) :=
  h.marks.pair (v:=fun i g b => bit (((p i).test ((p i).step (j i)) g).nice b))
    h.room h.columns hx hi hy hl

end RangeMode.AG
