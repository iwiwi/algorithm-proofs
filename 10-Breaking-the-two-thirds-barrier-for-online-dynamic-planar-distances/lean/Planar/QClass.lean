module
public import Planar.QAccept

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target
open scoped Classical
variable {V D F : Type} {n f h m : Nat} {A : Layout V D} {face : D → F}
  {w : D → Nat} {δ : V → V → Nat} {a b v t s x : V}
  {i j k l : Nat}

noncomputable def probe (ok : A.Valid face) (v : V) := (ok.stars.full v).choose

theorem probe_at (ok : A.Valid face) (v : V) : A.vertex (probe ok v) = v :=
  (ok.stars.full v).choose_spec

structure Model (A : Layout V D) (face : D → F) (n h f : Nat) (w : D → Nat)
    (δ : V → V → Nat) where
  G : A.Sphere face n h f
  E : A.Distances w δ
  c : A.Canonical w

namespace Model
variable (M : A.Model face n h f w δ) (L : A.Listing face m)

noncomputable def tree (v : V) := (M.E.directed M.G.toValid M.c v).choose

theorem directed (v : V) : A.Directed w δ v (M.tree v) :=
  (M.E.directed M.G.toValid M.c v).choose_spec

noncomputable def dual (v : V) := (coTree M.G (M.tree v) (face L.first)).choose

theorem root (v : V) : (M.dual L v).root = face L.first :=
  (coTree M.G (M.tree v) (face L.first)).choose_spec.1

theorem pair (v : V) : Pair (M.tree v) (M.dual L v) :=
  (coTree M.G (M.tree v) (face L.first)).choose_spec.2

noncomputable def side (i j : Nat) (v : V) := L.sector (M.dual L v) i j

def reject (i j : Nat) (v : V) := M.side L i j v (probe M.G.toValid v) ≠ 0

noncomputable def name (i j : Nat) (v : V) : Int ⊕ V :=
  if M.reject L i j v then .inr v else .inl (key δ (L.point i) (L.point j) v)

theorem side_spec (p : i < j) (q : j < m) (v : V) :
    A.Sector w δ (L.atD i) (L.atD j) v (M.side L i j v) :=
  L.valid_sector M.G M.E M.c (M.directed v) (M.root L v) (M.pair L v) p q

theorem origin (v : V) (p : j < m) : M.side L i j v (L.atD j) = 0 := by
  rw [side,L.at_face (M.root L v) (L.same j p)]
  simp [Listing.gap,Listing.InsideGap,Listing.number,light]

theorem singleton (i : Nat) (v : V) : M.side L i i v = fun _ => 0 := by
  funext d
  simp only [side,Listing.sector,Listing.gap,light]
  apply ite_eq_right; unfold Listing.InsideGap; omega

theorem at_most_one (p : i ≤ j) (q : j ≤ k) (r : k ≤ l)
    (u : l < m) (left : M.reject L i j v) : ¬ M.reject L k l v := by
  unfold reject at *
  rcases Nat.eq_or_lt_of_le p with rfl|t
  · rw [M.singleton] at left; contradiction
  rcases Nat.eq_or_lt_of_le r with rfl|e
  · rw [M.singleton]; simp
  · exact fun no => no (L.sector_one _ _ t q e u left)

theorem accepts (h : Meeting δ (L.point i) (L.point j) v x)
    (yes : ¬ M.reject L i j v) (p : i ≤ k) (r : k ≤ j) (q : j < m) :
    Via δ v (L.point k) x :=
  L.accept M.G M.E M.c (M.directed v) (M.root L v) (M.pair L v) h
    (probe_at M.G.toValid v) (Classical.byContradiction yes) p r q

theorem profile (same : M.name L i j v = M.name L i j t)
    (p : i ≤ k) (r : k ≤ j) (q : j < m) :
    (δ (L.point k) v:Int) - δ (L.point i) v = (δ (L.point k) t:Int) - δ (L.point i) t := by
  unfold name at same
  split at same <;> split at same <;> try contradiction
  · rw [Sum.inr.inj same]
  · rename_i hv ht
    obtain ⟨x,h⟩ := M.E.meeting M.G M.c (L.point i) (L.point j) v
    obtain ⟨y,d⟩ := M.E.meeting M.G M.c (L.point i) (L.point j) t
    have e := M.E.equal_meeting M.G M.c (Sum.inl.inj same) h d
    subst y
    have a := M.accepts L h hv p r q
    have b := M.accepts L d ht p r q
    have u := h.common.1
    have z := d.common.1
    unfold Via at *
    omega

theorem shared_key {d : D} (a : A.Uses w δ v d (L.point i))
    (b : A.Uses w δ v d (L.point j)) (p : ¬M.reject L i j v) :
    M.name L i j v = .inl (key δ (L.point i) (L.point j) (A.vertex d)) := by
  rw [name,ite_eq_right p]
  unfold Uses at a b
  simp only [Sum.inl.injEq,key]
  omega

end Model
end Planar.QCircuit.Layout
