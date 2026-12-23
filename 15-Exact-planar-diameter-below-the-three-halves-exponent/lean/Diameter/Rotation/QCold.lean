module

public import Diameter.Rotation.QTrim

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {k : Nat}
  {a : A.Tree} {P Q : F → Prop} {d e : D} {x y : F}

def Tri (A : Layout V D) := ∀ d, A.next (A.next (A.next d)) = d

theorem corner (ok : A.Valid face) (tri : A.Tri) (h : face d = face e) :
    e = d ∨ e = A.next d ∨ e = A.next (A.next d) := by
  have t := (ok.regions.iff d e).mp h
  clear h
  induction t with
  | refl => exact .inl rfl
  | more _ ih =>
    rcases ih with rfl|rfl|rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inl (tri _)

theorem next_vertex (ok : A.Valid face) (d) : A.vertex (A.next d) = A.End d :=
  ok.stars.fixed _

theorem cliff (ok : A.Valid face) (tri : A.Tri) (l : a.Shallow (fun _ => True))
    (h : face d = face e) : a.depth (A.vertex d) ≤ a.depth (A.vertex e) + 1 := by
  rcases corner ok tri h with rfl|rfl|rfl
  · omega
  · rw [next_vertex ok]
    exact l _ trivial
  · have r := l (A.rev (A.next (A.next d))) trivial
    unfold End at r
    rw [ok.dual] at r
    have t := next_vertex ok (A.next (A.next d))
    rw [tri] at t
    rw [t]
    exact r

def Cold (a : A.Tree) (face : D → F) (k : Nat) (x : F) :=
  ∀ d, face d = x → k ≤ a.depth (A.vertex d)

abbrev Ice (a : A.Tree) (face : D → F) (k : Nat) :=
  (A.mirror face).Component (Cold a face k)

theorem cold_star (ok : A.Valid face) (tri : A.Tri) (l : a.Shallow (fun _ => True))
    (b : k < a.depth (A.vertex d)) : Cold a face k (face d) :=
  fun _ e => by have := cliff ok tri l e.symm; omega

theorem star (ok : A.Valid face) (h : (A.mirror face).Inside P Q)
    (hot : ∀ u, A.vertex u = A.vertex d → P (face u))
    (eq : A.vertex d = A.vertex e) : Q (face d) = Q (face e) := by
  let L v := A.vertex v = A.vertex d ∧ Q (face d) = Q (face v)
  have step : ∀ v, L v → L (A.rot v) := by
    rintro v ⟨vv,eq⟩
    have same := (ok.stars.fixed _).trans vv
    refine ⟨same,eq.trans ?_⟩
    rw [across ok]
    exact h v (hot _ vv) (by have := hot _ same; rw [across ok] at this; exact this)
  exact (Along.transport L step ((ok.stars.iff _ _).mp eq) ⟨rfl,rfl⟩).2

theorem warm_equal (ok : A.Valid face)
    (h : (A.mirror face).Inside (Neg (Cold a face k)) Q) (d : D)
    (dep : a.depth (A.vertex d) < k) :
    Q (face d) = Q (face (a.pick a.root)) := by
  let x := A.vertex d
  have all : ∀ u, A.vertex u = A.vertex d → Neg (Cold a face k) (face u) := by
    intro u eq c
    have := c u rfl
    rw [eq] at this
    omega
  have first := star ok h all (a.origin x).symm
  by_cases r : x = a.root
  · rwa [r] at first
  have dec := a.less r
  have rdep : a.depth (A.vertex (A.rev (a.pick x))) < k := Nat.lt_trans dec dep
  have after := warm_equal ok h _ rdep
  have next : Neg (Cold a face k) (face (A.rev (a.pick x))) :=
    fun c => Nat.not_le_of_lt rdep (c _ rfl)
  exact first.trans ((h (a.pick x) (all _ (a.origin x)) next).trans after)
termination_by a.depth (A.vertex d)
decreasing_by exact dec

theorem warm (ok : A.Valid face) (a : A.Tree) (k) :
    (A.mirror face).Connected (Neg (Cold a face k)) := by
  intro Q h u v x y
  have hit : ∀ w, Neg (Cold a face k) w → Q w = Q (face (a.pick a.root)) := by
    intro w t
    apply Classical.byContradiction
    intro not
    apply t
    intro d e
    exact Nat.le_of_not_lt fun md => not (e ▸ warm_equal ok h d md)
  exact (hit u x).trans (hit v y).symm

theorem hot (_ok : A.Valid face) (a : A.Tree) (k : Nat) (pos : 0 < k) :
    ¬Cold a face k (face (a.pick a.root)) := by
  intro cold
  have := cold _ rfl
  rw [a.origin,a.zero] at this
  omega

theorem cold_edge (ok : A.Valid face) (tri : A.Tri) (l : a.Shallow (fun _ => True))
    (ch : A.Cross face (Cold a face k) d) : a.depth (A.vertex d) = k := by
  have level (u) (e : face u = face d) : Cold a face k (face d) → k ≤ a.depth (A.vertex u) :=
    fun c => c _ e
  have low : k ≤ a.depth (A.vertex d) := by
    by_cases b : Cold a face k (face d)
    · exact level d rfl b
    · have l : Cold a face k (face (A.rev d)) := Classical.byContradiction fun no =>
        ch (propext (by simp [b,no]))
      have := l _ (across ok d)
      rwa [ok.stars.fixed] at this
  have high : a.depth (A.vertex d) ≤ k := by
    apply Nat.le_of_not_lt
    intro gt
    have m := cold_star ok tri l gt
    have u := cold_star (d:=A.rot d) ok tri l (by rwa [ok.stars.fixed])
    rw [across ok] at u
    exact ch (propext (by simp [m,u]))
  exact Nat.le_antisymm high low

theorem ice_edge (ok : A.Valid face) (tri : A.Tri) (l : a.Shallow (fun _ => True))
    (ch : A.Cross face (Ice a face k x) d) : Horizontal a k d := by
  have p : A.Cross face (Cold a face k) d := Component.sub ok.mirror ch
  exact ⟨cold_edge ok tri l p,cold_edge ok tri l (p.turn ok)⟩

theorem upper_rim (ok : A.Valid face) (tri : A.Tri) (l : a.Shallow (fun _ => True))
    (pos : 0 < k) (x : F) : Rim a face k (Ice a face k x) :=
  by
    have t := Component.complement ok.mirror (warm ok a k) (hot ok a k pos) x
    have eq : Neg (Neg (Cold a face k)) = Cold a face k := by funext u; simp [Neg]
    rw [eq] at t
    exact ⟨t,fun _ => ice_edge ok tri l⟩

theorem lower_rim (ok : A.Valid face) (tri : A.Tri) (l : a.Shallow (fun _ => True))
    (k : Nat) (x : F) : Rim a face k (Neg (Ice a face k x)) := by
  constructor
  · have e : Neg (Neg (Ice a face k x)) = Ice a face k x := by funext v; simp [Neg]
    rw [e]
    exact Component.connected ok.mirror _ _
  · exact fun _ hit => ice_edge ok tri l ((neg_cut (A.mirror face) _ _).mp hit)

end Planar.QCircuit.Layout
