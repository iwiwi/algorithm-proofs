module
public import Reach.RibbonMerge
public import Reach.Disk

@[expose] public section

/-! Compatibility between a child's local interface and the union of
all children’s interfaces. A foreign label is an isolated vertex in
both the physical child and its materialized graph. -/
namespace Reach.Ribbons
open Flux Words Signs Contours
variable {V : Type} {Q P : Net V} {R : Rel V} {T U A C : PredV V} {x y : V}

def supports (R : Rel V) (A : PredV V) := ∀ x y, R x y → A x ∧ A y

theorem plain_uses (h : uses P A) : supports (plain P) A :=
  fun _ _ ⟨_,_,e⟩ => h _ _ e

theorem use_plain (h : supports (plain P) A) : uses P A :=
  fun a b e => h _ _ ⟨a.2,b.2,e⟩

theorem confined (h : supports R A) (r : Path R x y) :
    x = y ∨ (A x ∧ A y) := by
  induction r with
  | nil => exact .inl rfl
  | step _ e ih =>
    have k := h _ _ e
    exact .inr ⟨ih.elim (fun eq => eq.symm ▸ k.1) And.left,k.2⟩

theorem enlarge (old : Cert P Q T) (phys : uses P A) (priv : uses Q C)
    (inside : ∀ x, U x → A x → T x) (kept : ∀ x, U x → C x → T x) :
    Cert P Q U := by
  refine ⟨old.trueDeck,old.codeDeck,?_,?_⟩
  · intro x y a b
    constructor
    · intro r
      rcases confined (plain_uses phys) r with rfl|⟨i,j⟩
      · exact .nil
      exact (old.proj x y (inside _ a i) (inside _ b j)).mp r
    · intro r
      rcases confined (plain_uses priv) r with rfl|⟨i,j⟩
      · exact .nil
      exact (old.proj x y (kept _ a i) (kept _ b j)).mpr r
  · intro x y a b single
    constructor
    · intro r
      rcases confined (A := liftSet A) phys r with rfl|⟨i,j⟩
      · exact .nil
      exact (old.signs x y (inside _ a i) (inside _ b j) single).mp r
    · intro r
      rcases confined (A := liftSet C) priv r with rfl|⟨i,j⟩
      · exact .nil
      exact (old.signs x y (kept _ a i) (kept _ b j) single).mpr r

theorem erase_usage (h : uses P A) : uses (separate (plain P)) A :=
  fun _ _ e => plain_uses h _ _ e.1

theorem erase_voltage {E : Type} {p : Ends V E} {L : List E} {z : Signal E}
    (h : Respects P L p z) : Respects (separate (plain P)) L p zero := by
  intro a b e
  obtain ⟨i,m,j⟩ := physical h e.1
  exact ⟨i,m,j,by rw [e.2,Bool.xor_self]; rfl⟩

theorem erase_real {E : Type} {p : Ends V E} {L : List E} (h : InGraph R p L) :
    Respects (separate R) L p zero := by
  intro a b e
  obtain ⟨i,m,j⟩ := h _ _ e.1
  exact ⟨i,m,j,by rw [e.2,Bool.xor_self]; rfl⟩

end Reach.Ribbons
