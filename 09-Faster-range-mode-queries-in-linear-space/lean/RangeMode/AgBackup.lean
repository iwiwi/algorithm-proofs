module

public import RangeMode.AgDesk

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed Deep Fringe Ladder
variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {l x y j b t : I → Nat} {m : I → Mem} {u : I → Option Nat}

theorem Scalars.denseWords (h : Scalars e a) (hb : Know e (fun i => (a i).H.body)) :
    Addr e (fun i => Dense.words (a i).core) :=
  h.fields.add (h.classes.addr.mul (h.groups.capProduct hb h.room) h.room) h.room

theorem Guide.bodyTime (h : Guide e a l) :
    Eval e (fun i => (a i).H.body) (fun i => (a i).B) := by
  apply h.body.mono
  intro i
  exact Nat.le_trans (square_time _) (Nat.le_trans ((a i).power (by decide : 3≤1024))
    (a i).strong)

structure Pick (e : Env I) (u : I → Option Nat) : Prop where
  flag : Flag e (fun i => (u i).isSome)
  val : Know e (fun i => (u i).getD 0)

theorem Pick.pull {J : Type} {g : Env J} {f : J → I} (h : Pick e u)
    (hf : Refines e g f) :
    Pick g (fun j => u (f j)) := ⟨h.flag.pull hf,h.val.pull hf⟩

theorem Pick.choose (h : Pick e u)
    (k : ∀ {J : Type} {g : Env J} {f : J → I},
      Refines e g f → (∀ i, u (f i)=none) → Eval g (fun i => x (f i)) (fun i => t (f i))) :
    Eval e (fun i => (u i).getD (x i)) t := by
  apply Eval.casesLE h.flag (Know.zero _)
  · let P := fun i => bit (u i).isSome ≤ 0
    have hu : ∀ i : Subtype P, u i.val=none := by
      intro i
      have hh : bit (u i.val).isSome ≤ 0 := i.property
      cases he : u i.val with
      | none => rfl
      | some _ => rw [he] at hh; contradiction
    apply (k (e.on_refines Subtype.val) hu).congr
    intro i; rw [hu i]; rfl
  apply ((h.val.eval t).cut _).congr
  intro i
  have hi : 0<bit (u i.val).isSome := i.property
  cases he : u i.val with
  | none => rw [he] at hi; contradiction
  | some _ => rfl

theorem Reader.pick (h : Reader e m) (he : Room e) (hx : Know e x) :
    Pick e (fun i => if m i 0=0 then none else some (x i)) := by
  have hk := h.read (Know.zero _)
  have hf := Flag.lt he (Know.zero _) (hk.pos.max hk.neg)
  have hb : Flag e (fun i => (if m i 0=0 then none else some (x i)).isSome) := by
    apply hf.congr
    intro i
    split
    · rename_i hz; simp [hz]
    rename_i hz
    rw [decide_eq_true (by omega)]; rfl
  refine ⟨hb,(hb.choose hx (Know.zero _)).congr ?_⟩
  intro i; split <;> rfl

theorem Pick.congr {v : I → Option Nat} (h : Pick e u)
    (he : ∀ i, u i=v i) : Pick e v := (funext he : u=v) ▸ h

theorem Scalars.check (h : Scalars e a) (hx : Know e x) (hy : Know e y)
    (hm : Reader e m) :
    Pick e (fun i => ((a i).grid.check (m i) (x i) (y i)).val) := by
  have hu := (hm.atIndex h.G (h.anchor hx)).atIndex h.G (h.anchor hy)
  have hv := ((hu.view h.room.one).move ((hx.mod h.M).capProduct h.M h.room)).nat (hy.mod h.M)
  have hp := hu.pick h.room hv
  apply hp.congr
  intro i
  dsimp only [Twin.Grid.check]
  split <;> split <;> first | rfl | contradiction

end RangeMode.AG
