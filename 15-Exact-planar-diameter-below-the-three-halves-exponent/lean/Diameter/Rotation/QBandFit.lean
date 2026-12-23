module

public import Diameter.Rotation.QCold

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {i j : Nat}
  {a : A.Tree} {P Q : F → Prop} {d e : D} {x y : V}

def Surrounded (A : Layout V D) (face : D → F) (Q : F → Prop) (x : V) :=
  ∀ d, A.vertex d = x → Q (face d)

theorem Rim.rich (ok : A.Valid face) (r : Rim a face j Q)
    (dep : j < a.depth (A.vertex d)) (p : Q (face d)) :
    A.Surrounded face Q (A.vertex d) := by
  intro e eq
  let S u := A.vertex u = A.vertex d ∧ Q (face u)
  have f : ∀ u, S u → S (A.rot u) := by
    rintro u ⟨v,q⟩
    refine ⟨(ok.stars.fixed _).trans v,?_⟩
    rw [across ok]
    apply Classical.byContradiction
    intro no
    have same := (r.level u (fun ne => no (Eq.mp ne q))).1
    rw [v] at same
    omega
  exact (Along.transport S f ((ok.stars.iff _ _).mp eq.symm) ⟨rfl,p⟩).2

theorem Rim.transport (ok : A.Valid face) (r : Rim a face j Q)
    (arc : a.Under x y) (gt : j < a.depth x) (hit : A.Surrounded face Q y) :
    A.Surrounded face Q x := by
  induction arc with
  | self => exact hit
  | child u nu p ih =>
    have large := Nat.lt_of_lt_of_le gt p.le
    have l := Nat.lt_trans large (a.less nu)
    have src := hit _ (a.origin u)
    have dst : Q (face (A.rev (a.pick u))) := by
      apply Classical.byContradiction
      intro no
      have v := (r.level _ (fun e => no (Eq.mp e src))).1
      rw [a.origin] at v
      omega
    exact ih (r.rich ok large dst)

theorem peak_select (ok : A.Valid face) (tri : A.Tri) (l : a.Shallow (fun _ => True))
    (j : Nat) (e : D) :
    ∃ Q, Rim a face j Q ∧ (peak a e ≤ j → ∀ v, ¬ Q v) ∧
      ((∀ v, ¬Q v) ∨ Q = Ice a face j (face e)) ∧
      (j < a.depth (A.vertex e) → A.Surrounded face Q (A.vertex e)) ∧
      (j < a.depth (A.End e) → A.Surrounded face Q (A.End e)) := by
  by_cases le : peak a e ≤ j
  · unfold peak at le
    exact ⟨_,Rim.empty ok _ _,fun _ _ x => x,.inl (fun _ x => x),
      fun h => False.elim (by omega),fun h => False.elim (by omega)⟩
  by_cases z : j = 0
  · subst j
    have c : ∀ v, Ice a face 0 (face e) v := by
      intro v
      have cold : ∀ w, Cold a face 0 w := fun _ _ _ => Nat.zero_le _
      refine ⟨cold _,cold _,fun Q h => ?_⟩
      exact propext (uniform (full ok.mirror) (fun d _ => Iff.of_eq (h d (cold _) (cold _))) _ _)
    refine ⟨Ice a face 0 (face e),⟨?_,fun _ => ice_edge ok tri l⟩,fun h => False.elim (le h),
      .inr rfl,fun _ _ _ => c _,fun _ _ _ => c _⟩
    exact fun _ _ _ _ x _ => False.elim (x (c _))
  have r := upper_rim ok tri l (Nat.pos_of_ne_zero z) (face e)
  refine ⟨_,r,fun h => False.elim (le h),.inr rfl,?_,?_⟩
  · intro dep
    exact r.rich ok dep (Component.self _ (cold_star ok tri l dep))
  · intro dep
    have high : Cold a face j (face (A.rev e)) := cold_star (d:=A.rev e) ok tri l dep
    have start : Cold a face j (face e) := by
      have t : j < a.depth (A.vertex (A.next e)) := by rw [next_vertex ok]; exact dep
      have m := cold_star ok tri l t
      rwa [ok.regions.fixed] at m
    exact r.rich (d:=A.rev e) ok dep
      (Component.next (A:=A.mirror face) (d:=e) (Component.self _ start) high)

theorem Cycle.select (c : Cycle a face P e) (tri : A.Tri) (lt : i < j) (w : F) :
    ∃ s : Stripe a face, s.lo = i ∧ s.hi = j ∧ s.bottom = Neg (Ice a face i w) ∧
      ((∀ v, ¬s.top v) ∨ s.top = Ice a face j (face e)) ∧ (j < peak a e → ∃ y, s.top y) ∧ Fits s P e := by
  obtain ⟨Q,r,off,kind,src,dst⟩ := peak_select c.valid tri c.bfs j e
  let s : Stripe a face := ⟨i,j,lt,_,Q,lower_rim c.valid tri c.bfs i w,r⟩
  refine ⟨s,rfl,rfl,rfl,kind,?_,⟨?_,off⟩⟩
  · intro h
    unfold peak at h
    rcases (show j < a.depth (A.vertex e) ∨ j < a.depth (A.End e) by omega) with u|u
    · exact ⟨_,src u e rfl⟩
    exact ⟨_,dst u (A.rev e) rfl⟩
  intro d central p
  have low : i ≤ a.depth (A.vertex d) := by
    have yes : Ice a face i w (face d) := Classical.byContradiction central.1.1
    exact yes.2.1 d rfl
  refine ⟨low,Nat.le_of_not_lt ?_⟩
  intro high
  change j < a.depth (A.vertex d) at high
  have front : ¬Q (face d) := central.1.2
  have back : ¬Q (face (A.rev d)) := central.2.2
  rcases (c.edges _).mp p with (rfl|rfl)|⟨_,x,nx,h,diff⟩
  · exact front (src high _ rfl)
  · exact front (dst high _ rfl)
  have deeper : j < a.depth x := by
    rcases h with rfl|rfl
    · rwa [a.origin] at high
    · exact Nat.lt_trans high (a.less nx)
  have around : A.Surrounded face Q x := by
    by_cases t : a.Under x (A.vertex e)
    · exact r.transport c.valid t deeper (src (Nat.lt_of_lt_of_le deeper t.le))
    · have u : a.Under x (A.End e) :=
        Classical.byContradiction fun no => diff (propext (by simp [t,no]))
      exact r.transport c.valid u deeper (dst (Nat.lt_of_lt_of_le deeper u.le))
  rcases h with rfl|rfl
  · exact front (around _ (a.origin x))
  · exact back (around _ (by rw [a.dual,a.origin]))

end Planar.QCircuit.Layout
