module

public import Diameter.Contour

@[expose] public section

namespace Diameter.PathOrder

open Planar.QCircuit Planar.Target Planar.QFace
open scoped Classical

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f i j : Nat}
  {t : A.Tree} {x : V} {d e s : D}

noncomputable def rank (t : A.Tree) (s : D) := offset (contour t) s

theorem rank_inj (S : A.Sphere face n h f) (eq : rank t s d = rank t s e) :
    d = e := offset_inj (full S t s d) (full S t s e) eq

theorem rank_next (S : A.Sphere face n h f) (ne : contour t d ≠ s) :
    rank t s (contour t d) = rank t s d + 1 := by
  have O : Orbits (contour t) (fun _ => ()) :=
    ⟨by rintro ⟨⟩; exact ⟨s,rfl⟩,fun a b => ⟨fun _ => full S _ _ _,fun _ => rfl⟩⟩
  exact offset_next S.darts O rfl ne

theorem rise {P : Nat → Prop} (lt : i < j) (no : ¬P i) (yes : P j) :
    ∃ k, i ≤ k ∧ k < j ∧ ¬P k ∧ P (k+1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hit : P j
    · have ne : i ≠ j := fun eq => no (eq ▸ hit)
      obtain ⟨k,a,b,x,y⟩ := ih (by omega) hit
      exact ⟨_,a,by omega,x,y⟩
    exact ⟨j,by omega,by omega,hit,yes⟩

theorem enter_before (S : A.Sphere face n h f) (ne : x ≠ t.root)
    (lt : rank t s d < rank t s e) (no : ¬t.Under x (A.vertex d)) (yes : t.Under x (A.vertex e)) :
    rank t s d ≤ rank t s (A.rev (t.pick x)) ∧ rank t s (A.rev (t.pick x)) < rank t s e := by
  let P k := t.Under x (A.vertex (visit (contour t) s k))
  have first : ¬P (rank t s d) := by rw [show P (rank t s d) = _ from
    congrArg (fun z => t.Under x (A.vertex z)) (offset_ok (full S t s d)).1]; exact no
  have last : P (rank t s e) := by unfold P rank; rw [(offset_ok (full S t s e)).1]; exact yes
  obtain ⟨k,lo,hi,left,right⟩ := rise lt first last
  let z := visit (contour t) s k
  have changed : t.Under x (A.vertex z) ≠ t.Under x (A.vertex (contour t z)) :=
    fun eq => left (Eq.mpr eq right)
  have id : z = A.rev (t.pick x) := by
    rcases (part S.toValid ne z).mp changed with up|down
    · exact (left (show t.Under x (A.vertex z) by rw [up,t.origin]; exact .self)).elim
    exact down
  rw [←id,show rank t s z = k from offset_fixed (full S t s e) (Nat.le_of_lt hi)]
  exact ⟨lo,hi⟩

theorem inside_bounds (S : A.Sphere face n h f) (start : A.vertex s = t.root)
    (ne : x ≠ t.root) (hit : t.Under x (A.vertex d)) :
    rank t s (A.rev (t.pick x)) < rank t s d ∧ rank t s d ≤ rank t s (t.pick x) := by
  have after (e) (yes : t.Under x (A.vertex e)) :
      rank t s (A.rev (t.pick x)) < rank t s e := by
    have no : ¬ t.Under x (A.vertex s) := by
      intro h
      have := h.le
      rw [start,t.zero] at this
      have := t.positive ne
      omega
    have lt : rank t s s < rank t s e := by
      have zero : rank t s s = 0 := offset_start _ _
      have neq : rank t s s ≠ rank t s e := fun eq => no ((rank_inj S eq) ▸ yes)
      omega
    exact (enter_before S ne lt no yes).2
  refine ⟨after d hit,Nat.le_of_not_gt (fun bad => ?_)⟩
  have earlier := after (t.pick x) (by rw [t.origin]; exact .self)
  let next := contour t (t.pick x)
  have no : ¬t.Under x (A.vertex next) := by
    unfold next
    rw [location S.toValid,ite_eq_left (show t.on (t.pick x) from .inl (t.up_pick ne))]
    exact t.parent_ne ne
  have ns : next ≠ s := by
    intro eq
    have loop := offset_ne (full S t s d) (show 0 < rank t s (t.pick x)+1 by omega)
      (show rank t s (t.pick x)+1 ≤ rank t s d by omega)
    unfold rank at loop
    rw [visit,visit,(offset_ok (full S t s (t.pick x))).1] at loop
    exact loop eq.symm
  have step : rank t s next = rank t s (t.pick x)+1 := rank_next S ns
  have neq : rank t s next ≠ rank t s d := fun eq => no ((rank_inj S eq) ▸ hit)
  have := (enter_before S ne (by omega : rank t s next < rank t s d) no hit).1
  omega

end Diameter.PathOrder
