module
public import Planar.QQuota

@[expose] public section

namespace Planar.QQuota
open Planar.QCircuit Planar.Credit
open scoped Classical
variable {U N : Type} {n H : Nat} (I : Index U n) (f : U → N)
    (before mark : U → Prop) (k : N) {x : U}

def keep (before mark : U → Prop) (x : U) := before x ∧ ¬ mark x
def drop (before mark : U → Prop) (x : U) := before x ∧ mark x

noncomputable def after (I : Index U n) (f : U → N) (before mark : U → Prop) (H : Nat) :=
  fill I f (keep before mark) H

noncomputable def added (I : Index U n) (f : U → N) (before mark : U → Prop) (H : Nat) (x : U) :=
  after I f before mark H x ∧ ¬ keep before mark x

theorem quota_keep {old : U → N} (cap : Cap I old before H)
    (same : ∀ x, ¬ mark x → old x = f x) : Cap I f (keep before mark) H := by
  intro k
  refine Nat.le_trans (I.count_le ?_) (cap k)
  rintro x ⟨⟨h,u⟩,t⟩
  exact ⟨h,(same _ u).trans t⟩

theorem conservation (p : Cap I f (keep before mark) H) :
    I.count before + I.count (added I f before mark H) =
      I.count (after I f before mark H) + I.count (drop before mark) := by
  have b : I.count (drop before mark) + I.count (keep before mark) = I.count before :=
    I.split_count before mark
  have e := I.split_count (after I f before mark H) (keep before mark)
  have t : I.count (fun x => after I f before mark H x ∧ keep before mark x) =
      I.count (keep before mark) := I.count_eq (fun _ =>
        ⟨fun h => h.2,fun h => ⟨contains _ _ _ p h,h⟩⟩)
  rw [t] at e
  unfold added
  omega

end Planar.QQuota
