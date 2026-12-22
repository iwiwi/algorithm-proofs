module

public import RangeMode.AgLoad

@[expose] public section

namespace RangeMode.AG
open RAM Machine

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {x y z t : I → Nat} {d : I → Fine.Data}

/-- The protected registers and visible prefix are compatible with at least
one legal machine state. -/
def Active (e : Env I) (i : I) : Prop :=
  ∃ r m, Ready e i r m ∧ Valid (e.a i).w ⟨0,r,m⟩

theorem Eval.active (hx : Eval e x t) (i : I) (hi : Active e i) :
    x i<2^(e.a i).w := by
  obtain ⟨r,m,hr,hv⟩ := hi
  obtain ⟨b,C,hb⟩ := hx e.d id (fun _ h => h)
  obtain ⟨u,gu,_,he⟩ := hb i r m hr hv
  rw [←he]; exact (gu.valid hv).1 _

theorem Know.active (hx : Know e x) (i : I) (hi : Active e i) :
    x i<2^(e.a i).w := Eval.active hx i hi

theorem Eval.withActive (h : Eval (e.cut (Active e)) (fun i => x i.val) (fun i => t i.val)) :
    Eval e x t := by
  intro k ρ hp
  obtain ⟨b,C,hb⟩ := h k ρ hp
  refine ⟨b,C,?_⟩
  intro i r m hr hv
  have ha : Active e i := ⟨_,_,hr,⟨fun j => hv.1 (ρ j),hv.2⟩⟩
  exact hb ⟨i,ha⟩ r m ⟨hr.regs,hr.mem⟩ hv

theorem Know.withActive (h : Know (e.cut (Active e)) (fun i => x i.val)) : Know e x :=
  Eval.withActive (t:=fun _ => 0) h

theorem Integer.withActive {v : I → Int}
    (h : Integer (e.cut (Active e)) (fun i => v i.val)) : Integer e v :=
  ⟨Know.withActive h.pos,Know.withActive h.neg⟩

theorem Word.pull (hx : Word e x) (h : Refines e g f) : Word g (fun i => x (f i)) := by
  intro i; rw [h.same]; exact hx _

theorem Room.pull (he : Room e) (h : Refines e g f) : Room g :=
  ⟨fun j => by rw [h.same]; exact he.width _,fun j => h.top j (he.mem _),
    fun j => by rw [h.same]; exact he.high _⟩

theorem Loaded.pull (he : Loaded e x d) (h : Refines e g f) :
    Loaded g (fun i => x (f i)) (fun i => d (f i)) := by
  refine ⟨he.room.pull h,he.base.pull h,he.size.pull h,
    fun j => Nat.le_trans (he.fits _) (h.seen j),?_⟩
  intro j k hk
  rw [h.mem j _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (he.fits _))]
  exact he.copy _ _ hk

theorem Know.wrapAdd (hx : Know e x) (hy : Know e y) :
    Know e (fun i => (x i+y i)%2^(e.a i).w) :=
  hx.op hy .add (fun _ _ _ => rfl)

theorem Know.wrapMul (hx : Know e x) (hy : Know e y) :
    Know e (fun i => (x i*y i)%2^(e.a i).w) :=
  hx.op hy .mul (fun _ _ _ => rfl)

theorem wraps {a b m : Nat} (ha : a<m) (hb : b<m) (h : m ≤ a+b) :
    (a+b)%m < a := by
  rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]
  omega

end RangeMode.AG
