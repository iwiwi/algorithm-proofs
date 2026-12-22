module
public import Reach.NumberedChoices

@[expose] public section

/-! The path to the selected representative uses exactly the stored horizontal choices. Parent cuts certify each choice is indispensable. -/
namespace Reach.Cotree
open Flux Portal Alg Word
variable {V P E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r x y z : V} {e b : E} {U : List P} {W : List V} {v : V → Nat} {u : E → Nat}
  {i j k m n R : Nat}
variable {f prev : V → V} {tag : V → E} {T : Options} {A : DF.State} {D : Tree Nat}
  {G : Items} {l : V → Nat}

structure Parents (d : Ends V E) (L : List E) (v : V → Nat) (f prev : V → V) (tag : V → E)
    (A : DF.State) (G : Items) : Prop where
  one : Inject v
  forest : DF.Forest A (erase G)
  root : Rooted v A f
  reps : Reps (whole d L) f
  selected : ∀ x, outside f x → tag x ∈ L ∧ joins d (tag x) x (prev x) ∧ DF.child A (v (prev x)) (v x)

theorem of_choices (c : Image d L v u G) (g : DF.View A (erase G)) (t : Rooted v A f)
    (m : Selections d L v u (fun x y => parent A x y = true) (outside f) T prev tag) :
    Parents d L v f prev tag A G := by
  refine ⟨c.one,g.toForest,t,t.reps c g,?_⟩
  intro x h
  obtain ⟨p,q,b⟩ := m.sound _ h
  simp [parent] at b
  exact ⟨p,q,t.present _,b.1,Ne.symm b.2⟩

namespace Parents
variable (a : Parents d L v f prev tag A G)
include a

theorem child (h : outside f x) : DF.child A (v (prev x)) (v x) := (a.selected _ h).2.2

theorem same (h : outside f x) : f x = f (prev x) :=
  a.reps.same _ _ ⟨_,(a.selected _ h).1,(a.selected _ h).2.1⟩

theorem equal (c : Signal V) (b : ∀ x, outside f x → delta d c (tag x) = false)
    (x : V) : c x = c (f x) := by
  by_cases k : f x = x
  · rw [k]
  rw [a.same k,←equal c b (prev x)]
  have u := b x k
  rw [delta_pair (a.selected _ k).2.1] at u
  cases h : c x <;> cases t : c (prev x) <;> simp [h,t] at *
termination_by DF.pre A (v x)
decreasing_by exact (a.forest.parent_edge (a.child k)).2.1

open Classical in
noncomputable def paint (v : V → Nat) (A : DF.State) (x z : V) :=
  decide (DF.anc A (v x) (v z))

theorem cut (h : outside f x) : delta d (paint v A x) (tag x) = true := by
  rw [delta_pair (a.selected _ h).2.1]
  have q := a.child h
  have u : ¬DF.anc A (v x) (v (prev x)) :=
    fun m => q.2.2 (a.forest.antisymm (a.forest.parent_edge q).1 m)
  simp [paint,a.forest.refl (a.root.present x),u]

theorem other (h : outside f y) (k : y≠x) : delta d (paint v A x) (tag y) = false := by
  rw [delta_pair (a.selected _ h).2.1]
  have b := a.child h
  have r : DF.anc A (v x) (v y) ↔ DF.anc A (v x) (v (prev y)) := by
    refine ⟨fun p => ?_,fun p => a.forest.trans p (a.forest.parent_edge b).1⟩
    rw [←b.2.1]
    exact (a.forest.climb p (fun e => k (a.one e.symm))).1
  simp [paint,r]

end Parents

end Reach.Cotree
