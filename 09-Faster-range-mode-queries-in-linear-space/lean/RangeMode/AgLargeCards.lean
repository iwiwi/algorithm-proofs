module

public import RangeMode.AgClipFill

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet Thin

theorem tint_rad (a : Band.Params) : a.bins.base*a.bins.base=a.Z^4 := by
  rw [bin_base,←Nat.pow_add]

theorem card_survey (a : Band.Params) {n k : Nat} (hn : n≤a.Q) (hk : k≤62) :
    n*(a.B*a.Z^k)≤surveyWork a := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans hn (Nat.le_mul_of_pos_left _ a.gp)))
  rw [←Nat.mul_assoc]; exact stage_mono _ hk

variable {I : Type} {e : Env I} {a : I → Band.Params} {j : I → Nat}
  {u : I → Tint.Family} {m X : I → Tape} {S : I → Deep.Mask} {v : I → Tint.Card}

theorem FamilyPlan.bigCard (h : FamilyPlan e a j u) (w : BinInput e a S X) :
    Writes e (fun i => (h.kit i).big)
      (fun i => (h.kit i).first (S i) (X i))
      (fun i => (a i).B*(a i).Z^39) (fun i => (a i).Z^19) := by
  unfold Clip.Kit.first Clip.Kit.table Clip.Kit.big
  refine (Writes.times (t:=fun i => (a i).Z^39) h.bins.groups
    (fun _ => Zpower_pos ..) ?_).mono ?_
  · intro J g f k hf hk hi
    exact (h.pull hf).clipFill ((w.pull hf).items hk hi)
  exact fun i => Nat.mul_le_mul_right _ (a i).bins.count_le

theorem FamilyPlan.extendedCard (h : FamilyPlan e a j u) (p : Moduli e a m)
    (c : CardData e a v) :
    Writes e (fun i => Tint.extended (h.kit i))
      (fun i => Tint.opposite (h.kit i) (m i) (v i).choose (v i).val)
      (fun i => (a i).B*(a i).Z^43) (fun i => (a i).Z^19) := by
  have hn := (h.Zpow 4 (by decide)).congr
    (fun i => (tint_rad (a i)).symm)
  unfold Tint.extended Tint.opposite
  refine (Writes.times (t:=fun i => (a i).B*(a i).Z^39) hn
    (fun i => Nat.mul_pos (a i).bp (Zpower_pos ..)) ?_).mono ?_
  · intro J g f k hf hk hi
    exact (h.pull hf).bigCard ((c.pull hf).label (p.pull hf) hk
      (fun i => Nat.le_trans (Nat.le_of_lt (hi i))
        (Nat.le_trans (Nat.le_of_eq (tint_rad _)) (powerN _ (by decide)))))
  intro i
  rw [tint_rad,Nat.mul_left_comm,←Nat.pow_add]; exact Nat.le_refl _

def leftTable (c : Tint.Catalog) (u : Tint.Family) :=
  pack c.p.big (fun i => c.p.table (c.strip (c.mods u) (u.left i)))

def rightTable (c : Tint.Catalog) (u : Tint.Family) :=
  pack (Tint.extended c.p) (fun i => Tint.opposite c.p (c.mods u) (u.right i).choose (u.right i).val)

theorem FamilyPlan.largeCount (h : FamilyPlan e a j u) (ht : Know e (fun i => (a i).zone.types)) :
    Know e (fun i => (h.catalog i).A) :=
  ((h.delay.mul ht.addr h.room).mul h.G.addr h.room).know (h.nat
    (fun i => Nat.le_trans (large_limit _) (a i).QN))

theorem FamilyPlan.leftTable (h : FamilyPlan e a j u) (ht : Know e (fun i => (a i).zone.types))
    (p : Moduli e a h.mods) :
    Writes e (fun i => (h.catalog i).Awords) (fun i => AG.leftTable (h.catalog i) (u i))
      (fun i => surveyWork (a i)) (fun i => (a i).Z^19) := by
  unfold Tint.Catalog.Awords AG.leftTable
  refine (Writes.times (t:=fun i => (a i).B*(a i).Z^39) (h.largeCount ht)
    (fun i => Nat.mul_pos (a i).bp (Zpower_pos ..)) ?_).mono ?_
  · intro J g f k hf hk hi
    exact (h.pull hf).bigCard ((h.get hf hk hi).1.unshifted (p.pull hf))
  exact fun _ => card_survey _ (large_limit _) (by decide)

theorem FamilyPlan.rightTable (h : FamilyPlan e a j u) (ht : Know e (fun i => (a i).zone.types))
    (p : Moduli e a h.mods) :
    Writes e (fun i => (h.catalog i).Bwords) (fun i => AG.rightTable (h.catalog i) (u i))
      (fun i => surveyWork (a i)) (fun i => (a i).Z^19) := by
  unfold Tint.Catalog.Bwords AG.rightTable
  refine (Writes.times (t:=fun i => (a i).B*(a i).Z^43) (h.largeCount ht)
    (fun i => Nat.mul_pos (a i).bp (Zpower_pos ..)) ?_).mono ?_
  · intro J g f k hf hk hi
    exact (h.pull hf).extendedCard (p.pull hf) (h.get hf hk hi).2
  exact fun _ => card_survey _ (large_limit _) (by decide)

end RangeMode.AG
