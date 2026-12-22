module
public import Reach.ApexNodes

@[expose] public section

/-! An actual connected instance for the static embedding and wheel construction, including when the input support has no edges. -/
namespace Reach.Apex
open Wagner
variable {V I : Type} {G H : Rel V} {F : Rel I} {x y z h t : V}
  {A B P : PredV V} {c : V → V} {b : I → PredV V} {i j k : I}
open Alg Process
noncomputable section
variable {g : Source} {x y z n : Nat}

def draw (g : Source) := DF.atlas (augmented g) (List.range (g.n+2))

theorem star (g : Source) :
    Star (Wave.arc (augmented g)) (DF.plain (DF.sym g.raw)) (owner g) (g.n+1) := by
  refine ⟨symmetric g,?_,?_⟩
  · intro x y e n m
    rcases aug.mp e with a|a|a
    · obtain ⟨s,t⟩ := DF.sym_range a.1
      exact ⟨a,(original s t).mpr (.edge a.1)⟩
    · exact False.elim (m a.2.symm)
    exact False.elim (n a.2.symm)
  intro x e
  rcases aug.mp e with a|a|a
  · have := (DF.sym_range a.1).2; omega
  · exact a.1.2
  have := a.1.1; omega

theorem range (a : Wave.arc (augmented g) x y) : x < g.n+2 := by
  rcases aug.mp a with a|a|a
  · have := (DF.sym_range a.1).1; omega
  · have := a.1.1; omega
  rw [←a.2]; omega

theorem spans (a : x < g.n+2) : Path (Wave.arc (augmented g)) x (g.n+1) := by
  by_cases m : x < g.n
  · obtain ⟨u,v⟩ := fixed m
    have p := (original m u).mp v.2.symm
    apply Path.step (u:=owner g x) _ (aug.mpr (.inr (.inl ⟨v,rfl⟩)))
    apply p.expand
    intro j k t
    by_cases e : j=k
    · subst k; exact .nil
    exact Path.edge (aug.mpr (.inl ⟨t,e⟩))
  rcases (show x = g.n ∨ x = g.n+1 by omega) with e|e
  · rw [e]
    exact .edge (aug.mpr (.inr (.inl ⟨⟨Nat.le_refl _,by simp [owner]⟩,rfl⟩)))
  rw [e]; exact .nil

theorem incident (a : x < g.n+2) : endAt (Wave.arc (augmented g)) x := by
  have e : Wave.arc (augmented g) g.n (g.n+1) :=
    aug.mpr (.inr (.inl ⟨⟨Nat.le_refl _,by simp [owner]⟩,rfl⟩))
  have step {y} (p : Path (Wave.arc (augmented g)) x y) (b : endAt (Wave.arc (augmented g)) y) :
      endAt (Wave.arc (augmented g)) x := by
    induction p with
    | nil => exact b
    | step _ v ih => exact ih ⟨_,v⟩
  exact step (spans a) ⟨_,symmetric g e⟩

theorem correct (g) : DF.Correct (augmented g) (List.range (g.n+2)) (draw g) := by
  apply DF.Input.correct
  · exact fun _ _ h => ⟨List.mem_range.mpr (range h),symmetric g h⟩
  rw [proper]; exact (star g).promise (DF.minor_promise g)

theorem component (g) : Nonempty (Wheel.Component (augmented g) (draw g).2) := by
  obtain ⟨y,e⟩ := incident (g:=g) (x:=g.n+1) (by omega)
  have u := (correct g).surface (g.n+1) y (by rw [proper]; exact e)
  have m : DF.atPart (augmented g) (g.n+1) = Wave.arc (augmented g) := by
    funext x z; apply propext
    rw [DF.atPart,proper]
    exact ⟨fun h => h.2.2,fun u =>
      ⟨(symmetric g).rev (spans (range u)),(symmetric g).rev (spans (range (symmetric g u))),u⟩⟩
  rw [m] at u
  obtain ⟨d,t⟩ := u
  apply Wheel.realize (n:=g.n+2) d (fun _ _ h => ⟨range h,range (symmetric g h)⟩)
  exact t

end

end Reach.Apex
