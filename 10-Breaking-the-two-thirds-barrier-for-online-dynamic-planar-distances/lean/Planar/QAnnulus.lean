module
public import Planar.QClass

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target Planar.QOrder
open scoped Classical

variable {V D F : Type} {n f h m g : Nat} {A : Layout V D} {face : D → F}
  {w : D → Nat} {δ : V → V → Nat} {a b v : V} {d e : D} {i j k l : Nat}

theorem uses_reverse (ok : A.Valid face) :
    A.Uses (w ∘ A.rev) (fun x y => δ y x) a d v ↔ A.Uses w δ v (A.rev d) a := by
  simp only [Uses,End,Function.comp_apply,ok.dual]
  omega

theorem sent_reverse (ok : A.Valid face) (w : D → Nat) (δ : V → V → Nat) (v a : V) (d : D) :
    A.sent (w ∘ A.rev) (fun x y => δ y x) v a d = -A.sent w δ a v d := by
  simp only [sent,uses_reverse ok,ok.dual]
  omega

def Model.transpose (C : A.Model face n h f w δ) :
    A.Model face n h f (w ∘ A.rev) (fun x y => δ y x) :=
  ⟨C.G,C.E.reverse C.G.toValid,Canonical.reverse C.G.toValid C.c⟩

namespace Listing
variable (L : A.Listing face m)

/-- Suffix on the source circle, with orientation from its first gap. -/
noncomputable def turn (i : Nat) (d : D) :=
  light (face L.first = face d ∧ L.number i ≤ offset A.next L.first d)

theorem turn_sub (p : i < j) (q : j < m) (t : face L.first = face d) :
    L.turn i d - L.turn j d = L.gap i j d := by
  have := L.strict p q
  simp only [turn,t,true_and,gap,light]
  split <;> split <;> split <;> unfold InsideGap at * <;> omega

theorem turn_far (i : Nat) (t : face L.first ≠ face d) :
    L.turn i d = 0 := by simp [turn,t,light]

end Listing

namespace Model
variable (C : A.Model face n h f w δ) (L : A.Listing face m)

/-- Remove the source-face jumps to obtain a potential on whole faces. -/
noncomputable def level (i j : Nat) (v : V) (r : F) :=
  if r = face L.first then 0 else C.side L i j v (C.G.regions.full r).choose

theorem level_at (p : i < j) (q : j < m) (v : V) (d : D) :
    C.level L i j v (face d) =
      C.side L i j v d - (L.turn i d - L.turn j d) := by
  by_cases t : face L.first = face d
  · rw [level,ite_eq_left t.symm,L.turn_sub p q t,side,L.at_face (C.root L v) t,Int.sub_self]
  · rw [level,ite_eq_right (Ne.symm t),L.turn_far i t,L.turn_far j t,Int.sub_zero,Int.sub_zero]
    have nr : (A.mirror face).vertex d ≠ (C.dual L v).root :=
      fun h => t ((C.root L v).symm.trans h.symm)
    exact congrArg (L.gap i j) ((C.dual L v).ray_same nr
      (e:=(C.G.regions.full (face d)).choose) (C.G.regions.full _).choose_spec.symm).symm

theorem level_first (i j : Nat) (v : V) : C.level L i j v (face L.first) = 0 :=
  ite_eq_left rfl

theorem level_bit (i j : Nat) (v : V) (r : F) :
    C.level L i j v r = 0 ∨ C.level L i j v r = 1 := by
  unfold level
  split
  · exact .inl rfl
  · exact L.gap_valid ..

theorem level_remote (p : i < j) (q : j < m) (v : V) (e : face L.first ≠ face d) :
    C.side L i j v d = C.level L i j v (face d) := by
  rw [C.level_at L p q,L.turn_far i e,L.turn_far j e,Int.sub_zero,Int.sub_zero]

theorem side_flow (p : i < j) (q : j < m) (v : V) :
    A.acrossEdge (C.side L i j v) = A.stem w δ (L.point i) (L.point j) v :=
  L.sector_stem C.G C.E C.c (C.directed v) (C.root L v) (C.pair L v) p q

theorem level_grad (p : i < j) (q : j < m) (v : V) :
    (A.mirror face).grad (C.level L i j v) =
      fun d => (A.sent w δ (L.point i) v d - A.acrossEdge (L.turn i) d) -
        (A.sent w δ (L.point j) v d - A.acrossEdge (L.turn j) d) := by
  funext d
  have r := congrFun (C.side_flow L p q v) d
  unfold acrossEdge stem at r
  change C.level L i j v (face d) - C.level L i j v (face (A.rev d)) = _
  rw [C.level_at L p q,C.level_at L p q,acrossEdge,acrossEdge]
  omega

end Model
end Planar.QCircuit.Layout
