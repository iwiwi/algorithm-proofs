module

public import RangeMode.AgDraft

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Balance

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {a : I → Band.Params} {p : I → Table} {u : I → Tint.Family}
  {j k s : I → Nat} {m : I → Tape}

theorem GameLog.earlier (l : GameLog e p (fun i => (p i).rounds)) (h : GameBoard e a p)
    (hk : Know e k) (hi : ∀ i, k i<(p i).rounds) :
    Know e (fun i => (p i).game.seed (k i)) :=
  (l.prev h hk hi).congr (fun i => ite_eq_left (hi i))

theorem GameLog.throughLast (l : GameLog e p (fun i => (p i).rounds))
    (h : GameBoard e a p) (last : Know e (fun i => (p i).game.seed (p i).rounds))
    (hk : Know e k) (hi : ∀ i, k i≤(p i).rounds) :
    Know e (fun i => (p i).game.seed (k i)) := by
  apply Know.casesLE h.length hk
  · exact (last.cut _).congr (fun i => congrArg _ (Nat.le_antisymm i.property (hi i.val)))
  have hf := e.on_refines (Subtype.val (p:=fun i => k i<(p i).rounds))
  exact (l.pull hf).earlier (h.pull hf) (hk.pull hf) (fun i => i.property)

structure Moduli (e : Env I) (a : I → Band.Params) (m : I → Tape) : Prop
    extends Scalars e a where
  limit : ∀ i k, m i k<(a i).bins.base
  read : ∀ {J : Type} {g : Env J} {f : J → I} {k : J → Nat},
    Refines e g f → Know g k → (∀ i, k i≤(a (f i)).bins.groups) →
    Know g (fun i => m (f i) (k i))

theorem Moduli.pull (h : Moduli e a m) (hf : Refines e g f) :
    Moduli g (fun i => a (f i)) (fun i => m (f i)) :=
  ⟨h.toScalars.pull hf,fun _ => h.limit _,fun hg => h.read (hf.trans hg)⟩

theorem FamilyPlan.moduli (h : FamilyPlan e a j u)
    (l : GameLog e h.draft (fun i => (a i).bins.groups))
    (last : Know e (fun i => (h.draft i).game.seed (a i).bins.groups)) :
    Moduli e a h.mods := by
  refine ⟨h.toScalars,fun i k => (h.modLegal i k).2,?_⟩
  intro J g f k hf hk hi
  have hs := (l.pull hf).throughLast (h.draftBoard.pull hf) (last.pull hf) hk hi
  exact (h.toScalars.pull hf).floorAdd hs (fun _ => Balance.Game.seed_lt _ _)

theorem Moduli.atBin (h : Moduli e a m) (hk : Know e k)
    (hi : ∀ i, k i≤(a i).bins.span) :
    Know e (fun i => m i (k i/(a i).bins.width)) := by
  apply h.read (Refines.refl e) (hk.div h.binWidth)
  intro i
  exact Nat.le_trans (Nat.div_le_div_right (hi i))
    (Nat.le_of_eq (Nat.mul_div_cancel _ (width_positive _)))

theorem Moduli.bounded (h : Moduli e a m) (i : I) (j : Nat) : m i j≤(a i).N :=
  Nat.le_trans (Nat.le_of_lt (h.limit i j)) (base_limit _)

theorem Moduli.header (h : Moduli e a m) :
    Writes e (fun i => (a i).bins.groups)
      (fun i k => (Tint.modWord (m i) k : Int)) (fun i => surveyWork (a i)) s := by
  refine (Writes.constant h.bins.groups ⟨?_⟩).mono
    (fun i => Nat.le_trans (groups_d _) (Nat.le_trans (a i).dq
      (Nat.le_trans (a i).QW (surveyW _))))
  intro J g f k hf hk hi
  have u := h.pull hf
  have hy := h.read hf hk (fun i => Nat.le_of_lt (hi i))
  have hs := hk.add u.room.one (u.nat (fun i =>
    Nat.le_trans (hi i) (Nat.le_trans (groups_d _) (dN _))))
  exact hy.mul (h.read hf hs hi) (u.square (fun i => by
    rw [Nat.pow_two]; exact Nat.mul_le_mul (u.bounded i _) (u.bounded i _)))

end RangeMode.AG
