module
public import Reach.IndexComparisons

@[expose] public section

/-! Select a witness of minimum or maximum weight. Duplication of eligible records does not affect the guarantee. -/
namespace Reach.Range
open Alg Word
variable {I J X Y Z : Type} {Γ : Env I} {P : X → Y → Prop} {h : Y → Nat} {B i j : Nat}
  {x : X} {y z : Y} {L R : List Y}

def prefer (big : Bool) (i j : Nat) := if big then j ≤ i else i ≤ j
instance (b : Bool) (i j : Nat) : Decidable (prefer b i j) := by
  unfold prefer; split <;> infer_instance

def best (b : Bool) (h : Y → Nat) (p q : Option Y) :=
  match p,q with
  | none,q => q
  | some a,none => some a
  | some a,some c => if prefer b (h a) (h c) then some a else some c

def Top (b : Bool) (h : Y → Nat) (A : PredV Y) : Option Y → Prop
  | none => ∀ y, ¬ A y
  | some y => A y ∧ ∀ z, A z → prefer b (h y) (h z)

variable {p q : Option Y} {A D : PredV Y} {b : Bool}

theorem pref_step {x y z : Nat} (s : prefer b x y) (t : prefer b y z) : prefer b x z := by
  cases b <;> simp [prefer] at * <;> omega

theorem pref_rev (k : ¬prefer b i j) : prefer b j i := by
  cases b <;> simp [prefer] at * <;> omega

theorem Top.ext (p₁ : Top b h A p) (k : ∀ y, A y ↔ D y) : Top b h D p :=
  (show A=D from funext fun y => propext (k y)) ▸ p₁

theorem Top.one (b : Bool) (h : Y → Nat) (y : Y) :
    Top b h (fun z => z=y) (some y) :=
  ⟨rfl,by rintro _ rfl; unfold prefer; split <;> exact Nat.le_refl _⟩

theorem Top.union (f : Top b h A p) (g : Top b h D q) :
    Top b h (fun y => A y ∨ D y) (best b h p q) := by
  cases p with
  | none => exact g.ext (by intro y; simp [show ¬A y from f y])
  | some a =>
    cases q with
    | none => exact f.ext (by intro y; simp [show ¬D y from g y])
    | some c =>
      rw [best]
      split
      · rename_i e
        exact ⟨.inl f.1,fun z m => m.elim (f.2 z) (fun t => pref_step e (g.2 z t))⟩
      rename_i e
      exact ⟨.inr g.1,fun z m => m.elim (fun t => pref_step (pref_rev e) (f.2 z t)) (g.2 z)⟩

theorem Top.witness (f : Top b h A p) (e : A y) :
    ∃ z, p = some z ∧ A z ∧ ∀ t, A t → prefer b (h z) (h t) := by
  cases p with
  | none => exact False.elim (f _ e)
  | some z => exact ⟨_,rfl,f⟩

theorem Top.hit (f : Top b h A p) : p.isSome = true ↔ ∃ y, A y := by
  cases p with
  | none => exact iff_of_false (fun h => nomatch h) (fun ⟨_,v⟩ => f _ v)
  | some x => exact iff_of_true rfl ⟨x,f.1⟩

theorem Top.force (f : Top b h A p) (e : A y) (u : ∀ z, A z → z = y) : p = some y := by
  obtain ⟨z,t,k,_⟩ := f.witness e
  rwa [u _ k] at t

theorem best_valid [Store Y] (a : valid B (Alg.put p)) (k : valid B (Alg.put q)) :
    valid B (Alg.put (best b h p q)) := by
  cases p <;> cases q <;> rw [best] <;> first | assumption | split <;> assumption

end Reach.Range
