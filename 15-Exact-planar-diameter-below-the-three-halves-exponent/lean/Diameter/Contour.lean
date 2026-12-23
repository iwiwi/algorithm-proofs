module

public import Diameter.DartSum

@[expose] public section

/-!
# One contour for a spanning tree and its complementary dual

At a tree dart cross its edge before rotating. At every other dart
rotate immediately. The orbit is single. A cut below a vertex of
the tree is crossed exactly twice, by the two orientations of
the parent edge.
-/

namespace Diameter.PathOrder

open Planar.QCircuit Planar.Target
open scoped Classical

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  {t : A.Tree} {b : (A.mirror face).Tree} {x : V} {d e s : D}

noncomputable def advance (t : A.Tree) (d : D) :=
  if t.on d then A.rev d else d

noncomputable def contour (t : A.Tree) (d : D) := A.rot (advance t d)

theorem on_tree (use : t.on d) : contour t d = A.next d :=
  by rw [contour,advance,ite_eq_left use]; rfl

theorem skip (no : ¬t.on d) : contour t d = A.rot d :=
  by rw [contour,advance,ite_eq_right no]

theorem twice (t : A.Tree) (d : D) : advance t (advance t d) = d := by
  by_cases use : t.on d
  · simp only [advance,use,(t.sym d).mp use,ite_true,t.dual]
  simp [advance,use]

theorem one (S : A.Sphere face n h f) (t : A.Tree) (d e : D)
    (eq : contour t d = contour t e) : d = e := by
  have same := (S.darts.pre_ok S.stars).one _ _ eq
  rw [←twice t d,←twice t e,same]

theorem dual (ok : A.Valid face) (p : Layout.Pair t b) : contour t = contour b := by
  funext d
  rcases p.cover d with use|other
  · rw [on_tree use,skip (p.disjoint _ use)]; rfl
  rw [skip ((p.rest _).mpr other),on_tree other,Layout.next_mirror ok]

theorem location (ok : A.Valid face) (t : A.Tree) (d : D) :
    A.vertex (contour t d) = if t.on d then A.End d else A.vertex d := by
  simp only [contour,ok.stars.fixed,advance]
  split <;> rfl

theorem part (ok : A.Valid face) (ne : x ≠ t.root) (d : D) :
    t.Under x (A.vertex d) ≠ t.Under x (A.vertex (contour t d)) ↔ A.Edge d (t.pick x) := by
  rw [location ok]
  by_cases use : t.on d
  · rw [ite_eq_left use]
    exact t.separate ne use
  rw [ite_eq_right use]
  exact iff_of_false (fun h => h rfl) (by
    rintro (rfl|rfl)
    · exact use (.inl (t.up_pick ne))
    exact use ((t.sym _).mp (.inl (t.up_pick ne))))

theorem reverse_reached (S : A.Sphere face n h f) (s : D) (ne : x ≠ t.root) :
    Along (contour t) s (t.pick x) ↔ Along (contour t) s (A.rev (t.pick x)) := by
  let p := Along (contour t) s
  let q d := light (t.Under x (A.vertex d))
  let m d := if p d then q d else 0
  let diff d := m d - m (contour t d)
  let a := t.pick x
  have hit : t.on a := .inl (t.up_pick ne)
  have stable (d) : p (contour t d) ↔ p d :=
    ⟨fun h => Along.trans h (S.darts.cyclic (one S t) d),fun h => .more h⟩
  have total : add S.darts.list diff = 0 := by
    unfold diff
    rw [add_sub,add_rename S.darts (one S t),Int.sub_self]
  have zero (d) (u : d ≠ a) (v : d ≠ A.rev a) : diff d = 0 := by
    have eq : t.Under x (A.vertex d) = t.Under x (A.vertex (contour t d)) :=
      Classical.byContradiction fun bad => ((part S.toValid ne d).mp bad).elim u v
    simp only [diff,m,stable,q,eq,Int.sub_self]
  have sum := add_two S.darts diff (Ne.symm (S.different a)) zero
  have yes : t.Under x (A.vertex a) := by unfold a; rw [t.origin]; exact .self
  have no : ¬ t.Under x (A.vertex (A.rev a)) := t.parent_ne ne
  have right : A.vertex (contour t a) = A.vertex (A.rev a) := by
    rw [location S.toValid,ite_eq_left hit]; rfl
  have left : A.vertex (contour t (A.rev a)) = A.vertex a := by
    rw [location S.toValid,ite_eq_left ((t.sym _).mp hit),Layout.End,S.dual]
  rw [total] at sum
  simp only [diff,m,stable,q,right,left,light,yes,no,ite_true,ite_false] at sum
  change p a ↔ p (A.rev a)
  by_cases l : p a <;> by_cases r : p (A.rev a) <;> simp [l,r] at *

theorem both (S : A.Sphere face n h f) (s : D) (use : t.on d) :
    Along (contour t) s d ↔ Along (contour t) s (A.rev d) := by
  have up (z) (a : t.Up z) :
      Along (contour t) s z ↔ Along (contour t) s (A.rev z) := by
    have q := reverse_reached S s a.1
    rwa [a.2] at q
  rcases use with u|r
  · exact up d u
  have := up _ r
  rw [t.dual] at this
  exact this.symm

theorem full (S : A.Sphere face n h f) (t : A.Tree) (s d : D) : Along (contour t) s d := by
  let p := Along (contour t) s
  have turn (e) (hit : p e) : p (A.rot e) := by
    by_cases use : t.on e
    · have go : p (contour t (A.rev e)) := .more ((both S s use).mp hit)
      rwa [on_tree ((t.sym _).mp use),Layout.next,t.dual] at go
    have go : p (contour t e) := .more hit
    rwa [skip use] at go
  let Q x := ∀ e, A.vertex e = x → p e
  have star (e) (hit : p e) : Q (A.vertex e) := by
    intro z eq
    exact Along.transport p turn ((S.stars.iff _ _).mp eq.symm) hit
  have step : ∀ d, t.on d → Q (A.vertex d) → Q (A.vertex (A.rev d)) :=
    fun d use h => star _ ((both S s use).mp (h d rfl))
  exact t.spans S.toValid Q step _ _ (star s .refl) d rfl

end Diameter.PathOrder
