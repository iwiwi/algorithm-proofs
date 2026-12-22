module

public import RangeMode.AgEmpty

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {p : I → Meet.Shape} {x j : I → Nat}

structure MeetStats (e : Env I) (p : I → Meet.Shape) : Prop where
  room : Room e
  r : Know e (fun i => (p i).r)
  level : Know e (fun i => (p i).e)
  small : Word e (fun i => (p i).Z^64)

theorem MeetStats.pull (h : MeetStats e p) (hf : Refines e g f) :
    MeetStats g (fun i => p (f i)) :=
  ⟨h.room.pull hf,h.r.pull hf,h.level.pull hf,h.small.pull hf⟩

theorem MeetStats.bound (h : MeetStats e p) {k : Nat} (hk : k≤64)
    (hx : ∀ i, x i ≤ (p i).Z^k) : Word e x :=
  h.small.le (fun i => Nat.le_trans (hx i) ((p i).bigger hk))

theorem MeetStats.little (h : MeetStats e p) (hx : ∀ i, x i ≤ (p i).Z) : Word e x :=
  h.bound (by decide : 1≤64) (fun i => by rw [Nat.pow_one]; exact hx i)

theorem MeetStats.t (h : MeetStats e p) : Know e (fun i => (p i).t) :=
  h.r.pow (h.little (fun i => Nat.le_of_lt (p i).small))

theorem MeetStats.Z (h : MeetStats e p) : Know e (fun i => (p i).Z) :=
  h.t.pow (h.little (fun _ => Nat.le_refl _))

theorem MeetStats.a (h : MeetStats e p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth) :
    Know e (fun i => (p i).a (j i)) := by
  have ha := hj.add h.room.one (h.little (fun i => by
    have hh := hi i; unfold Meet.Shape.depth at hh
    have := (p i).large; have := (p i).tall; have := (p i).small; omega))
  exact (h.r.sub (ha.div h.room.two)).pow (h.little (fun i =>
    Nat.le_trans ((p i).slots _) (Nat.le_of_lt (p i).small)))

theorem MeetStats.depthFit (h : MeetStats e p) : Word e (fun i => (p i).depth+1) :=
  h.little (fun i => by
    unfold Meet.Shape.depth
    have := (p i).large; have := (p i).tall; have := (p i).small; omega)

theorem MeetStats.depth (h : MeetStats e p) : Know e (fun i => (p i).depth) :=
  h.r.add h.room.one (h.depthFit.le (fun _ => Nat.le_succ _))

theorem MeetStats.n (h : MeetStats e p) (hj : Know e j) :
    Know e (fun i => (p i).n (j i)) := by
  have hy := h.level.add h.room.one (h.little (fun i => by
    have := (p i).large; have := (p i).tall; have := (p i).small; have := (p i).high; omega))
  exact (hy.sub hj).pow (h.little (fun i => (p i).num _))

theorem MeetStats.P (h : MeetStats e p) : Know e (fun i => (p i).P) :=
  (h.room.two.addr.mul ((h.level.capSum h.r h.room).exp h.room) h.room).know
    (h.little (fun i => (p i).sizeP))

theorem MeetStats.width (h : MeetStats e p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth) :
    Know e (fun i => ((p i).shape (j i)).n) := by
  apply (h.t.addr.mul (hj.addr.exp h.room) h.room).know
  apply h.little
  intro i
  have hh := (p i).circuit.span _ (hi i)
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide) :
    0<(p i).n (j i))) (Nat.le_trans (Nat.le_of_eq hh) (p i).sizeP)

theorem MeetStats.low (h : MeetStats e p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth) :
    Addr e (fun i => ((p i).shape (j i)).low) :=
  ((hj.capProduct (h.a hj hi) h.room).exp h.room).congr
    (fun _ => Nat.pow_mul ..)

theorem MeetStats.size (h : MeetStats e p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth) :
    Addr e (fun i => ((p i).shape (j i)).size) :=
  format_size (p:=fun i => (p i).shape (j i)) h.room (h.a hj hi) h.t (h.low hj hi)

end RangeMode.AG
