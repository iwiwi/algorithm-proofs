module
public import Reach.Balanced

@[expose] public section

/-! Combining the dual forest, balanced partition, subdivision,
table construction, and query theorems at an initial snapshot. -/
namespace Reach.Thirds
open Flux Tape Boundary
variable {V F E : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    {p : Ends V E} {d : Ends F E} {L : List E}
    {U : List V} {D : List F} {r : Dart E → Dart E}
    {W N H R : Nat} {t : PredV E}

omit [DecidableEq V] [DecidableEq E] [DecidableEq F] in
theorem span_extend (c : Full p L) (span : ∀ e, e ∈ L → Path (links p t) (p e).1 (p e).2)
    (x y : V) : Path (links p t) x y := by
  apply (c x y).expand
  rintro _ _ ⟨e,m,j⟩
  have u := span e m
  rcases j with q|q <;> rw [q] at u
  · exact u
  · exact reverse u

def initialWidth (faces R : Nat) := 3 + 2*(1+faces/R+2*R)

theorem original (s : Sphere p d L U D) (all : ∀ e, e ∈ L) (sub : Cubic p L)
    (positive : 0 < R) :
    ∃ t : PredV E, Decrement.Acyclic p t ∧ (∀ x y, Path (links p t) x y) ∧
      Width p t (initialWidth D.length R) := by
  by_cases nz : Nonempty E
  · letI : Inhabited E := ⟨Classical.choice nz⟩
    obtain ⟨st,_,inv,u,b,valid,_⟩ := Decrement.snapshot s sub positive
    have h := valid st u
    have alive : ∀ e, Decrement.surviving L st e := fun e => ⟨all e,b e⟩
    refine ⟨_,h.1,span_extend s.connected (fun _ _ => h.2.2.1 _ (alive _)),?_⟩
    intro a few
    have q := Decrement.exposure h a (fun _ => False) few
      (show Budget (fun _ : E => False) 0 from ⟨[],Nat.le_refl 0,fun _ k => k.elim⟩)
    exact q.sub (by unfold initialWidth; omega) (fun e c => ⟨.inl (alive e),c⟩)
  · have empty (e : E) : False := nz ⟨e⟩
    exact ⟨fun _ => False,fun _ k => k.elim,
      span_extend s.connected (fun e _ => (empty e).elim),
      fun _ _ => ⟨[],Nat.zero_le _,fun e _ => (empty e).elim⟩⟩

theorem instantiate (s : Sphere p d L U D) (o : Orders p d r) (ne : simpleEnds p)
    (all : ∀ e, e ∈ L) (sub : Cubic p L) (positive : 0 < R) :
    ∃ H, H ≤ 6*U.length.log2 ∧ ∀ dir,
      Certified p d r U L dir (initialWidth D.length R) H := by
  obtain ⟨t,a,b,c⟩ := original s all sub positive
  have data : Centre.Data p t U L := ⟨s.vertices,s.labels,fun _ _ => all _,sub,a⟩
  obtain ⟨H,h,height⟩ := Centre.hierarchy data b
  exact ⟨H,height,fun dir => certify s o ne all sub (fun _ => b _ _) h
    (Nat.le_add_right _ _) c dir⟩

end Reach.Thirds
