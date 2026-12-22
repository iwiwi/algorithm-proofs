module

public import RangeMode.AgActive

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

/-- Constant-time addressing of a zero-extended signed memory. A caller can
narrow its inputs, add parameters or temporarily retain a longer prefix. -/
structure Reader {I : Type} (e : Env I) (m : I → Mem) : Prop where
  tail : ∀ i j, 2^(e.a i).w-1 ≤ j → m i j=0
  get : ∀ {J : Type} {g : Env J} {f : J → I} {x : J → Nat},
    Refines e g f → Know g x → Integer g (fun i => m (f i) (x i))

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {x y : I → Nat} {d : I → Fine.Data} {m : I → Mem}

theorem Refines.refl (e : Env I) : Refines e e id :=
  ⟨Nat.le_refl _,fun _ => rfl,fun _ => Nat.le_refl _,fun _ h => h,
    fun _ => EqTo.refl _ _,fun _ _ _ h => h⟩

theorem Reader.read (h : Reader e m) (hx : Know e x) :
    Integer e (fun i => m i (x i)) := h.get (Refines.refl _) hx

theorem Reader.nat (h : Reader e m) (hx : Know e x) :
    Know e (fun i => (m i (x i)).toNat) := (h.read hx).pos

theorem Reader.pull (h : Reader e m) (hf : Refines e g f) :
    Reader g (fun i => m (f i)) :=
  ⟨fun i j hj => h.tail _ _ (by rw [hf.same] at hj; exact hj),
   fun hs hx => h.get (hf.trans hs) hx⟩

theorem Reader.cut (h : Reader e m) (P : I → Prop) :
    Reader (e.cut P) (fun i => m i.val) := h.pull (e.on_refines _)

theorem Reader.next (h : Reader e m) (x : I → Nat) : Reader (e.next x) m :=
  h.pull (e.next_refines x)

theorem Loaded.reader (h : Loaded e x d) :
    Reader e (fun i => Fine.read (d i)) := by
  constructor
  · intro i j hj
    have := h.fits i
    have := h.room.sees i
    have := h.room.width i
    rw [Fine.read,Array.getElem?_eq_none (by omega)]; rfl
  intro J g f v hf hv
  exact (h.pull hf).read hv

theorem Reader.shifted (h : Reader e m) (hx : Know e x) (hy : Know e y) :
    Integer e (fun i => m i (x i+y i)) := by
  apply Integer.withActive
  let P := Active e
  let g := e.cut P
  let z : Subtype P → Nat := fun i => (x i.val + y i.val)%2^(e.a i.val).w
  have hz : Know g z := (hx.wrapAdd hy).cut P
  apply Integer.casesLE (hx.cut P) hz
  · apply ((h.cut P).cut _ |>.read (hz.cut _)).congr
    intro i
    have ha := hx.active _ i.val.property
    have hb := hy.active _ i.val.property
    have hh := i.property
    change x i.val.val ≤ z i.val at hh
    have hu : x i.val.val+y i.val.val < 2^(e.a i.val.val).w :=
      Nat.lt_of_not_ge (fun hl => Nat.not_le.mpr (wraps ha hb hl) hh)
    exact congrArg (m i.val.val) (Nat.mod_eq_of_lt hu)
  apply (Integer.zero _).congr
  intro i
  apply Eq.symm
  apply h.tail
  apply Nat.le_trans (Nat.sub_le _ _)
  apply Nat.le_of_not_gt
  intro hu
  have hh := i.property
  change (x i.val.val+y i.val.val)%2^(e.a i.val.val).w < x i.val.val at hh
  rw [Nat.mod_eq_of_lt hu] at hh
  omega

theorem Reader.view (h : Reader e m) (hx : Know e x) :
    Reader e (fun i => Thin.view (m i) (x i)) := by
  constructor
  · intro i j hj
    exact h.tail i _ (Nat.le_trans hj (Nat.le_add_left ..))
  intro J g f y hf hy
  exact (h.pull hf).shifted (hx.pull hf) hy

end RangeMode.AG
