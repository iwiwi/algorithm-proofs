module

public import Diameter.Rotation.QOrbit
public import Diameter.Rotation.Reporting

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target Planar.QFace Planar.Reporting

variable {V F D : Type} {n h f m : Nat} {A : Layout V D} {face : D → F}
  {P : V → Prop} {x y : V} {c d : D} {i j k l : Nat}

/-- A list of selected corners in one turn starting at the given dart.
    Distinct selected corners can have the same vertex. -/
structure Listing (A : Layout V D) (face : D → F) (m : Nat) where
  first : D
  atD : Nat → D
  same : ∀ t, t < m → face first = face (atD t)
  later : ∀ t u, t < u → u < m →
    offset A.next first (atD t) < offset A.next first (atD u)

namespace Listing
variable (L : A.Listing face m)

def point (t : Nat) := A.vertex (L.atD t)

noncomputable def number (t : Nat) := offset A.next L.first (L.atD t)

def dart := visit A.next L.first

theorem along (ok : A.Valid face) (p : i < m) : Along A.next L.first (L.atD i) :=
  (ok.regions.iff _ _).mp (L.same i p)

theorem place (ok : A.Valid face) (p : i < m) : L.dart (L.number i) = L.atD i :=
  (offset_ok (L.along ok p)).1

theorem strict (p : i < j) (q : j < m) : L.number i < L.number j := L.later i j p q

theorem face_at (ok : A.Valid face) (t : Nat) : face L.first = face (L.dart t) :=
  (ok.regions.iff _ _).mpr (follows ..)

theorem crossing (ok : A.Valid face) (p : i < j) (q : j < m)
    (diff : P (L.point i) ≠ P (L.point j)) :
    ∃ t, L.number i ≤ t ∧ t < L.number j ∧ A.Cut P (L.dart t) := by
  let T t := P (A.vertex (L.dart t))
  have e : T (L.number i) ≠ T (L.number j) := by
    unfold T
    rw [L.place ok (by omega),L.place ok q]
    exact diff
  obtain ⟨t,l,r,u⟩ := between_change (L.strict p q) e
  refine ⟨t,l,r,?_⟩
  unfold T dart at u
  rw [visit,next,ok.stars.fixed] at u
  exact u

theorem avoid (G : A.Sphere face n h f) (B : A.Bond P)
    (p : i < j) (q : j < k) (r : k < l) (t : l < m)
    (u : P (L.point i) ≠ P (L.point j)) (v : P (L.point j) ≠ P (L.point k))
    (w : P (L.point k) ≠ P (L.point l)) : False := by
  obtain ⟨a,_,a₂,a₃⟩ := L.crossing G.toValid p (by omega) u
  obtain ⟨b,b₁,b₂,b₃⟩ := L.crossing G.toValid q (by omega) v
  obtain ⟨c,c₁,c₂,c₃⟩ := L.crossing G.toValid r t w
  have sep (s u) (lt : s < u) (top : u ≤ L.number l) : L.dart s ≠ L.dart u :=
    offset_ne (L.along G.toValid t) lt top
  have f (s) := (L.face_at G.toValid s).symm.trans (L.face_at G.toValid a)
  exact sep b c (by omega) (by omega) (B.face_degree G a₃ b₃ c₃ (f b) (f c)
    (Ne.symm (sep a b (by omega) (by omega))) (Ne.symm (sep a c (by omega) (by omega))))

theorem no_four (G : A.Sphere face n h f) (yes : A.Connected P) (no : A.Connected (Neg P)) :
    NoFour (fun t => P (L.point t)) m := by
  rintro i j k l a b c d ⟨t,u,v⟩
  have hit : ∃ d, A.Cut P d := by
    by_cases h : P (L.point i)
    · exact change G.toValid h (fun z => v (iff_of_true h z))
    · have q : P (L.point j) := Classical.byContradiction (fun z => v (iff_of_false h z))
      exact change G.toValid q h
  exact L.avoid G ⟨yes,no,hit⟩ a b c d (fun e => v (Iff.of_eq e))
    (fun e => v (t.trans (Iff.of_eq e).symm))
    (fun e => v (t.trans ((Iff.of_eq e).trans u.symm)))

theorem separate (G : A.Sphere face n h f) (a : i < j) (b : j < k)
    (c : k < l) (d : l < m) (left : A.Component P (L.point i) (L.point k))
    (right : A.Component (Neg P) (L.point j) (L.point l)) : False := by
  obtain ⟨B,cert,u,v,sub⟩ := subbond G.toValid left.1 right.1
  have p : A.Inside P B := by
    intro s h t
    exact Classical.byContradiction (fun q => sub _ q (propext (iff_of_true h t)))
  have q : A.Inside (Neg P) B := by
    intro s h t
    exact Classical.byContradiction (fun q => sub _ q (propext (iff_of_false h t)))
  exact L.no_four G cert.yes cert.no _ _ _ _ a b c d
    ⟨Iff.of_eq (left.2.2 B p),Iff.of_eq (right.2.2 B q),fun h => v (h.mp u)⟩

end Listing
end Planar.QCircuit.Layout
