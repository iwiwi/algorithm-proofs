module

public import RangeMode.AgGuard

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {x y l k : I → Nat} {d : I → Fine.Data}

structure Room (e : Env I) : Prop where
  width : ∀ i, 2 < 2^(e.a i).w
  mem : ∀ i, e.seen i ≤ (e.a i).hi
  high : ∀ i, (e.a i).hi ≤ 2^(e.a i).w

theorem Room.cut (h : Room e) (P : I → Prop) : Room (e.cut P) :=
  ⟨fun _ => h.width _,fun _ => h.mem _,fun _ => h.high _⟩

theorem Room.one (h : Room e) : Know e (fun _ => 1) :=
  Know.lit _ (fun i => Nat.lt_trans (by decide) (h.width i))

theorem Room.two (h : Room e) : Know e (fun _ => 2) := Know.lit _ h.width

theorem Room.sees (h : Room e) (i : I) : e.seen i ≤ 2^(e.a i).w :=
  Nat.le_trans (h.mem i) (h.high i)

theorem Room.load (h : Room e) (hx : Know e x) (hs : ∀ i, x i < e.seen i) :
    Know e (fun i => e.m i (x i)) :=
  hx.load hs (fun i => Nat.lt_of_lt_of_le (hs i) (h.mem i))

/-- Scalar representations used by the high branch. -/
structure Integer (e : Env I) (z : I → Int) : Prop where
  pos : Know e (fun i => (z i).toNat)
  neg : Know e (fun i => (-(z i)).toNat)

theorem Integer.pull {z : I → Int} (h : Integer e z) (hf : Refines e g f) :
    Integer g (fun j => z (f j)) := ⟨h.pos.pull hf,h.neg.pull hf⟩

theorem Integer.zero (e : Env I) : Integer e (fun _ => 0) :=
  ⟨Know.zero e,Know.zero e⟩

theorem Integer.ofNat (h : Know e x) : Integer e (fun i => (x i : Int)) :=
  ⟨h,(Know.zero e).congr (fun _ => by omega)⟩

theorem Integer.congr {z u : I → Int} (h : Integer e z) (he : ∀ i, z i = u i) :
    Integer e u := funext he ▸ h

theorem Integer.casesLE {z : I → Int} (hx : Know e x) (hy : Know e y)
    (hl : Integer (e.cut (fun i => x i≤y i)) (fun j => z j.val))
    (hr : Integer (e.cut (fun i => y i<x i)) (fun j => z j.val)) : Integer e z :=
  ⟨hx.casesLE hy hl.pos hr.pos,hx.casesLE hy hl.neg hr.neg⟩

theorem Integer.decode (h : Room e) (hx : Know e x) (hy : Know e y) :
    Integer e (fun i => signed (x i) (y i)) := by
  constructor
  · exact (hy.eqIf h.one (Know.zero _) hx).congr (fun _ => by unfold signed; split <;> omega)
  exact (hy.eqIf h.one hx (Know.zero _)).congr (fun _ => by unfold signed; split <;> omega)

structure Loaded (e : Env I) (k : I → Nat) (d : I → Fine.Data) : Prop where
  room : Room e
  base : Know e k
  size : Know e (fun i => (d i).size)
  fits : ∀ i, k i+2*(d i).size ≤ e.seen i
  copy : ∀ i, agrees (d i) (e.m i) (k i)

theorem Loaded.cut (h : Loaded e k d) (P : I → Prop) :
    Loaded (e.cut P) (fun i => k i.val) (fun i => d i.val) :=
  ⟨h.room.cut P,h.base.cut P,h.size.cut P,fun _ => h.fits _,fun _ => h.copy _⟩

theorem Loaded.inRange (h : Loaded e k d) (hx : Know e x) (hi : ∀ i, x i < (d i).size) :
    Integer e (fun i => Fine.read (d i) (x i)) := by
  have hl (i : I) := h.fits i
  have hw (i : I) := h.room.sees i
  have h₀ : Word e (fun i => 2*x i) :=
    fun i => by have := hi i; have := hl i; have := hw i; dsimp only; omega
  have h₁ : Word e (fun i => k i+2*x i) :=
    fun i => by have := hi i; have := hl i; have := hw i; dsimp only; omega
  have h₂ : Word e (fun i => k i+2*x i+1) :=
    fun i => by have := hi i; have := hl i; have := hw i; dsimp only; omega
  have v := h.base.add (h.room.two.mul hx h₀) h₁
  have t := v.add h.room.one h₂
  apply (Integer.decode h.room (h.room.load v ?_) (h.room.load t ?_)).congr
  · intro i
    have := hi i
    rw [Nat.add_assoc,h.copy i _ (by omega),h.copy i _ (by omega),image_even,image_odd,recover]
  · intro i; have := hi i; have := hl i; omega
  intro i; have := hi i; have := hl i; omega

theorem Loaded.read (h : Loaded e k d) (hx : Know e x) :
    Integer e (fun i => Fine.read (d i) (x i)) := by
  apply Integer.casesLE h.size hx
  · exact (Integer.zero _).congr (fun j => by rw [Fine.read,Array.getElem?_eq_none j.property]; rfl)
  exact (h.cut _).inRange (hx.cut _) (fun j => j.property)

end RangeMode.AG
