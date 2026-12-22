module
public import Reach.Planting

@[expose] public section

/-! Expanding the rotation system. Names are independent of a choice of orientation for an original edge. -/
namespace Reach.Wheel
open Flux Tape Alg Ports
variable {V E F : Type} {f : Frame V F E}
  {L : List E} {U : List V} {W : List F} {x y : Dart E} {i k n R : Nat}

def spoke (i : Nat) := pair 0 i
def forward (i : Nat) := pair 1 i
def backward (i : Nat) := pair 2 i
def rod (i k : Nat) := pair 0 (Nat.min i k)

def label (f : Frame V F E) : f.Edge → Nat
  | .inl e => rod (f.rank (e,false)) (f.rank (e,true))
  | .inr z => forward (f.rank z.val)

def name (f : Frame V F E) : Dart f.Edge → Nat
  | (.inl e,b) => spoke (f.rank (e,b))
  | (.inr z,false) => forward (f.rank z.val)
  | (.inr z,true) => backward (f.rank z.val)

theorem label_at (f : Frame V F E) (x : Dart E) :
    label f (f.rad x).1 = rod (f.rank x) (f.rank (twin x)) := by
  obtain ⟨e,b⟩ := x
  cases b
  · rfl
  change pair 0 (Nat.min _ _) = pair 0 (Nat.min (f.rank (e,true)) (f.rank (e,false)))
  exact congrArg (pair 0) (Nat.min_comm _ _)

theorem rod_end (f : Frame V F E) (e : E) :
    ∃ b, f.rank (e,b) = Nat.min (f.rank (e,false)) (f.rank (e,true)) := by
  rcases Nat.le_total (f.rank (e,false)) (f.rank (e,true)) with h|h
  · exact ⟨false,(Nat.min_eq_left h).symm⟩
  exact ⟨true,(Nat.min_eq_right h).symm⟩

theorem label_inj (f : Frame V F E) : Inject (label f) := by
  rintro (e|z) (a|w) eq <;> simp only [label,rod,forward,pair_iff] at eq
  · obtain ⟨b,m⟩ := rod_end f e
    obtain ⟨c,l⟩ := rod_end f a
    exact congrArg Sum.inl (congrArg Prod.fst (f.distinct (m.trans (eq.2.trans l.symm))))
  · omega
  · omega
  exact congrArg Sum.inr (Subtype.ext (f.distinct eq.2))

theorem name_inj (f : Frame V F E) : Inject (name f) := by
  intro a b eq
  rcases f.darts a with ⟨x,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩ <;>
    rcases f.darts b with ⟨y,rfl⟩|⟨w,rfl⟩|⟨w,rfl⟩ <;>
      simp [Frame.rad,Frame.front,Frame.back,name,spoke,forward,backward,pair_iff] at eq
  · exact congrArg f.rad (f.distinct eq)
  · exact congrArg f.front (Subtype.ext (f.distinct eq))
  exact congrArg f.back (Subtype.ext (f.distinct eq))

end Reach.Wheel
