module
public import Planar.QIntersect

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target Planar.QOrder
open scoped Classical
variable {V D F : Type} {n f h m g : Nat} {A : Layout V D} {face : D → F}
  {w : D → Nat} {δ : V → V → Nat} {a b v t : V} {d e : D} {i j k l : Nat}

theorem exchange (E : A.Distances w δ) (p : Meets δ a v b t) :
    δ a t + δ b v ≤ δ a v + δ b t := by
  obtain ⟨x,p,q⟩ := p
  have := E.triangle a x t
  have := E.triangle b x v
  rw [Via] at p q
  omega

theorem exchange_equal (E : A.Distances w δ) {x : V}
    (p : Via δ v a x) (q : Via δ t b x) (eq : δ a t + δ b v = δ a v + δ b t) :
    Via δ t a x ∧ Via δ v b x := by
  have := E.triangle a x t
  have := E.triangle b x v
  unfold Via at *
  omega

namespace Model
variable (C : A.Model face n h f w δ) (L : A.Listing face m) (R : A.Listing face g)
include C

theorem segment (a v : V) : A.Component (Via δ v a) a v :=
  C.E.path (fun _ s p => (C.E.bridge ((C.E.uses ..).mpr ⟨s,p⟩)).2) (C.start _ _)

theorem single_face (p : i < j) (q : j < k) (r : k < l) (s : l < m) :
    Meets δ (L.point i) (L.point k) (L.point j) (L.point l) := by
  apply Classical.byContradiction
  intro no
  have away : ∀ x, Via δ (L.point l) (L.point j) x → ¬Via δ (L.point k) (L.point i) x :=
    fun x u v => no ⟨x,v,u⟩
  have a := C.segment (L.point j) (L.point l)
  apply L.separate C.G p q r s (C.segment _ _)
  exact ⟨away _ a.1,away _ a.2.1,fun P h => a.2.2 P (fun d x y => h d (away _ x) (away _ y))⟩

theorem facing (diff : face L.first ≠ face R.first)
    (p : i < j) (q : j < m) (r : k < l) (s : l < g)
    (same : C.wind L R i k = C.wind L R j l) :
    Meets δ (L.point i) (R.point k) (L.point j) (R.point l) := by
  apply C.collision (C.strip_spokes L R diff p q r s same)
  intro d h
  by_cases u : A.sent w δ (L.point i) (R.point k) d = 0
  · right
    intro b
    have x := congrFun (C.side_flow L p q (R.point k)) d
    have y := congrFun (C.transpose.side_flow R r s (L.point j)) d
    change A.sent w δ (L.point j) (R.point l) d = 0 at b
    rw [acrossEdge,stem,sent_reverse C.G.toValid,sent_reverse C.G.toValid,b] at y
    rw [acrossEdge,stem,u] at x
    apply h
    unfold acrossEdge strip
    omega
  · exact .inl u

theorem face_monge (p : i < j) (q : j < k) (r : k < l) (s : l < m) :
    δ (L.point i) (L.point l) + δ (L.point j) (L.point k) ≤
      δ (L.point i) (L.point k) + δ (L.point j) (L.point l) :=
  exchange C.E (C.single_face L p q r s)

theorem annular_monge (diff : face L.first ≠ face R.first)
    (p : i < j) (q : j < m) (r : k < l) (s : l < g)
    (same : C.wind L R i k = C.wind L R j l) :
    δ (L.point i) (R.point l) + δ (L.point j) (R.point k) ≤
      δ (L.point i) (R.point k) + δ (L.point j) (R.point l) :=
  exchange C.E (C.facing L R diff p q r s same)

end Model
end Planar.QCircuit.Layout
