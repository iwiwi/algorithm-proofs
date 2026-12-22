module
public import Reach.ReverseEdges

@[expose] public section

/-! A simple original support gives distinct ordered adjacent port pairs. -/
namespace Reach.Ports.Frame
open Flux Tape
variable {V E F : Type} (f : Frame V F E) {L : List E} {U : List V} {W : List F}
    {x y : Dart E}

theorem radial_diff (s : Simple f.p) (x : Dart E) :
    site f.p (site f.ends (f.rad x)) ≠ site f.p (site f.ends (twin (f.rad x))) := by
  change _ ≠ site _ (site _ (f.rad (twin x)))
  rw [f.site_rad,f.site_rad]
  exact s.proper x

theorem neq_other (x y : f.Rim) (a : x.val = f.r y.val) (b : f.r x.val = y.val) : False := by
  have e : f.r (f.r y.val) = y.val := (congrArg f.r a.symm).trans b
  have m := x.property
  rw [a] at m
  exact (f.opposite y.property.1 e).mp m y.property

theorem simple (g : Simple f.p) : Simple f.ends := by
  constructor
  · rintro ⟨x,b⟩
    cases b
    · exact f.loopless _
    exact Ne.symm (f.loopless _)
  have fr (x : Dart E) (z : f.Rim) (a : x = z.val) (b : twin x = f.r z.val) : False := by
    exact g.proper x ((congrArg _ a).trans
      ((f.order.tail _).symm.trans (congrArg _ b.symm)))
  have br (x : Dart E) (z : f.Rim) (a : x = f.r z.val) (b : twin x = z.val) : False :=
    g.proper x ((congrArg _ a).trans ((f.order.tail _).trans (congrArg _ b.symm)))
  intro x y
  have a (z : Dart E) : twin (f.rad z) = f.rad (twin z) := rfl
  have c (z) : twin (f.front z) = f.back z := rfl
  have e (z) : twin (f.back z) = f.front z := rfl
  rcases f.darts x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases f.darts y with ⟨y,rfl⟩|⟨y,rfl⟩|⟨y,rfl⟩ <;>
    simp only [a,c,e,site_rad,front_site,back_site] <;> intro h t
  · rw [h]
  · exact (fr _ _ h t).elim
  · exact (br _ _ h t).elim
  · exact (fr _ _ h.symm t.symm).elim
  · exact congrArg _ (Subtype.ext h)
  · exact (f.neq_other x y h t).elim
  · exact (br _ _ h.symm t.symm).elim
  · exact (f.neq_other y x h.symm t.symm).elim
  · exact congrArg _ (Subtype.ext t)

end Reach.Ports.Frame
