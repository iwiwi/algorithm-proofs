module

public import RangeMode.AgSpill

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {x y z d l n t s : I → Nat} {v w : I → List Nat}

structure Pad (e : Env I) (d n : I → Nat) : Prop where
  room : Room e
  base : Know (e.showing d) d
  low : ∀ i, (e.a i).lo ≤ d i
  fit : ∀ i, d i+n i ≤ e.seen i

theorem Pad.visible (h : Pad e d n) : ∀ i, d i ≤ e.seen i :=
  fun i => Nat.le_trans (Nat.le_add_right _ _) (h.fit i)

theorem Pad.fixed (h : Pad e d n) : Refines (e.showing d) e id :=
  e.showing_refines _ h.visible h.room.mem

theorem Pad.prefix (h : Pad e d n) : Room (e.showing d) := h.room.showing h.visible

theorem Pad.shrink (h : Pad e d n) (hy : ∀ i, y i ≤ n i) : Pad e d y :=
  ⟨h.room,h.base,h.low,fun i => Nat.le_trans (Nat.add_le_add_left (hy i) _) (h.fit i)⟩

theorem Pad.region (h : Pad e d n) (hn : Know (e.showing d) n) : Region e d d n :=
  ⟨h.room,h.low,fun _ => Nat.le_refl _,h.fit,h.base,hn⟩

theorem Room.atWord (h : Room e) (h' : ∀ i, x i < e.seen i) : Word e x :=
  fun i => Nat.lt_of_lt_of_le (h' i) (h.sees i)

theorem Room.widen (h : Room e) (hl : ∀ i, l i ≤ d i) (hd : ∀ i, d i ≤ e.seen i) :
    Refines (e.showing l) (e.showing d) id :=
  (e.showing d).showing_refines l hl (h.showing hd).mem

theorem Env.hold (e : Env I) {d : I → Nat} {u : I → Tape}
    (he : ∀ i, EqTo (d i) (u i) (e.m i)) :
    Refines (e.showing d) ((e.replace u).showing d) id :=
  ⟨Nat.le_refl _,fun _ => rfl,fun _ => Nat.le_refl _,fun _ h => h,he,
    fun i _ _ hr => ⟨hr.regs,hr.mem.trans (he i)⟩⟩

def poured (e : Env I) (d : I → Nat) (v : I → List Nat) :=
  fun i => spill (e.m i) (d i) (recode (v i))

def Emit (e : Env I) (v : I → List Nat) (t : I → Nat) : Prop :=
  ∀ ⦃J : Type⦄ ⦃g : Env J⦄ ⦃f : J → I⦄ ⦃d : J → Nat⦄,
    Refines e (g.showing d) f → Pad g d (fun j => (v (f j)).length+1) →
    Act g (poured g d (fun j => v (f j))) (fun j => t (f j))

theorem Emit.pull (h : Emit e v t) (hf : Refines e g f) :
    Emit g (fun j => v (f j)) (fun j => t (f j)) :=
  fun {_} {_} {_} {_} hg hp => h (hf.trans hg) hp

theorem Emit.congr (h : Emit e v t) (he : ∀ i, v i=w i) : Emit e w t :=
  (funext he : v=w) ▸ h

theorem Emit.atTime (h : Emit e v t) (D : Nat) (ht : ∀ i, t i+1≤D*(s i+1)) :
    Emit e v s :=
  fun {_} {_} {f} _ hf hp => (h hf hp).atTime D (fun j => ht (f j))

theorem Emit.mono (h : Emit e v t) (ht : ∀ i, t i ≤ s i) : Emit e v s :=
  h.atTime 1 (fun i => by rw [Nat.one_mul]; exact Nat.succ_le_succ (ht i))

def Stored (e : Env I) (d : I → Nat) (v : I → List Nat) :=
  Buffer e d (fun i => (v i).length+1) (fun i => nth (recode (v i)))

theorem Pad.stored (h : Pad e d (fun i => (v i).length+1)) :
    Stored (e.replace (poured e d v)) d v := by
  have hr := e.hold (d:=d) (u:=poured e d v) (fun _ => spill_prefix (Nat.le_refl _))
  refine ⟨h.room.replace _,(h.base.pull hr).pull
    ((e.replace _).showing_refines d h.visible h.room.mem),h.fit,?_⟩
  exact fun _ _ hj => spill_take hj

theorem Stored.pull (h : Stored e d v) (hf : Refines e g f) :
    Stored g (fun j => d (f j)) (fun j => v (f j)) := Buffer.pull h hf

theorem Stored.length (h : Stored e d v) : Know e (fun i => (v i).length) :=
  Buffer.get h (Know.zero e) (fun _ => Nat.succ_pos _)

theorem Stored.cell (h : Stored e d v) (hx : Know e x) (hi : ∀ i, x i<(v i).length) :
    Know e (fun i => nth (v i) (x i)) := by
  have he := Buffer.room h
  have hj := hx.add he.one (he.atWord (fun i => by
    have := Buffer.fit h i; have := hi i; omega))
  have hr := Buffer.get h hj (fun i => Nat.succ_lt_succ (hi i))
  exact hr

end RangeMode.AG
