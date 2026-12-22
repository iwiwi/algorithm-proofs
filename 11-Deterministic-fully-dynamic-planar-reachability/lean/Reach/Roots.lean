module
public import Reach.PairRun

@[expose] public section

/-! The final parts are precisely the connected components, with
a genuine forest edge witnessing every nontrivial binary join. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}

def genuine (p : Ends V E) (L : List E) : VertexTree V → Prop
  | .leaf _ => True
  | .fork _ c =>
    (∃ e, e ∈ L ∧ (c false).set (p e).1 = true ∧ (c true).set (p e).2 = true) ∧
    ∀ b, genuine p L (c b)

theorem Run.genuine (r : Run p L B i C) (s : Parts p L B k)
    (h : ∀ x, Pairs.genuine p L (B x)) : ∀ x, Pairs.genuine p L (C x) := by
  induction r generalizing k with
  | stop => exact h
  | @more B C i m a r ih =>
    apply ih (made s a.toMatching)
    intro x
    rcases choices a.toMatching x with ⟨_,g⟩|⟨e,q,_,g⟩ <;> rw [g]
    · exact h x
    refine ⟨⟨e,(in_live.mp (a.good _ q).1).1,s.inside _,s.inside _⟩,?_⟩
    intro b; cases b <;> exact h _

theorem component (s : Parts p L B k) (g : live p L B = []) :
    cell B x y = true ↔ Path (links p (member L)) x y := by
  refine ⟨fun h => s.eq_path (s.mark.mp h),?_⟩
  intro h
  apply s.mark.mpr
  apply path_const _ _ h
  rintro u v ⟨e,l,j⟩
  have d : rep B (p e).1 = rep B (p e).2 := by
    apply Classical.byContradiction
    intro z
    have b : e ∈ live p L B := in_live.mpr ⟨l,z⟩
    rw [g] at b; contradiction
  rcases j with r|r <;> rw [r] at d
  · exact d
  exact d.symm

def History (p : Ends V E) (L : List E) (N : Nat) (B : V → VertexTree V) :=
  Run p L (Base V) (rounds N) B

structure Forest (p : Ends V E) (L : List E) (U : List V) (B : V → VertexTree V) : Prop
    extends Parts p L B (rounds U.length) where
  genuine : ∀ x, Pairs.genuine p L (B x)
  components : ∀ x y, cell B x y = true ↔ Path (links p (member L)) x y

theorem roots (P : Pool p L U) (h : History p L U.length B) : Forest p L U B := by
  have parts := Run.parts h (base _ _)
  rw [Nat.zero_add] at parts
  exact ⟨parts,Run.genuine h (base _ _) (fun _ => True.intro),
    fun _ _ => component parts (Run.finished h P (base _ _))⟩

end Reach.Pairs
