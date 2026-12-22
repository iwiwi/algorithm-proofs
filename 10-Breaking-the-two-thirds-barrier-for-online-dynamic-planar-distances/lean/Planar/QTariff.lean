module
public import Planar.QDimension
public import Planar.QArtificial

@[expose] public section

/-! A non-owning local copy is charged the artificial toll, even
    if the parent direction is currently cheaper. Every local walk
    projects to a no more expensive walk. -/
namespace Planar.QPiece
open Planar.QCircuit Planar.QCircuit.Layout
open scoped Classical

variable {p q : Piece} {fee : Nat} {w : p.D → Nat}

def Bounded (p : Piece) (fee : Nat) (w : p.D → Nat) := ∀ d, w d ≤ fee

theorem Piece.finite (w : p.D → Nat) (x y : p.V) : ∃ d, Exact p.graph w x y (some d) := by
  let P v := ∃ d, Walk p.graph w x v d
  have step : ∀ d, P (p.A.vertex d) → P (p.A.End d) := by
    rintro d ⟨c,q⟩
    exact ⟨_,q.append (.cons d (.nil _))⟩
  obtain ⟨_,h⟩ := p.G.link P step x y ⟨_,.nil _⟩
  obtain ⟨c,_,e⟩ := h.shorten
  exact ⟨_,e⟩

namespace Division
variable (C : Division p)

abbrev V (i : C.I) := (C.child i).V
abbrev D (i : C.I) := (C.child i).D

noncomputable def localPrice (fee : Nat) (w : p.D → Nat) (i : C.I) (e : C.D i) :=
  let d := (C.atChild i).d e
  if C.host d = i then w d else fee

theorem bound (small : Bounded p fee w) (i) :
    Bounded (C.child i) fee (C.localPrice fee w i) := by
  intro d
  simp only [localPrice]
  split
  · apply small
  · exact Nat.le_refl _

theorem owner_price (fee : Nat) (w : p.D → Nat) (d : p.D) :
    C.localPrice fee w (C.host d) (C.localDart d) = w d := by
  simp [localPrice,C.place]

theorem owner_tail (d : p.D) :
    (C.atChild (C.host d)).v ((C.child (C.host d)).graph.tail (C.localDart d)) = p.graph.tail d :=
  ((C.atChild _).tail _).trans (congrArg p.graph.tail (C.place _))

theorem owner_head (d : p.D) :
    (C.atChild (C.host d)).v ((C.child (C.host d)).graph.head (C.localDart d)) = p.graph.head d :=
  ((C.atChild _).head _).trans (congrArg p.graph.head (C.place _))

theorem always (small : Bounded p fee w) (i) (d : C.D i) :
    w ((C.atChild i).d d) ≤ C.localPrice fee w i d := by
  simp only [localPrice]
  split
  · exact Nat.le_refl _
  · exact small _

theorem assignment [DecidableEq p.D] (w : p.D → Nat) (fee : Nat) (e : p.D) (v : Nat)
    (i : C.I) (d : C.D i) :
    C.localPrice fee (set w e v) i d =
      if C.host e = i ∧ (C.atChild i).d d = e then v else C.localPrice fee w i d := by
  by_cases eq : (C.atChild i).d d = e
  · simp only [localPrice,eq,set,↓reduceIte,and_true]
    split <;> rfl
  · simp [localPrice,eq,set]

theorem untouched [DecidableEq p.D] (w : p.D → Nat) (fee : Nat) (e : p.D) (v : Nat)
    (i : C.I) (ne : C.host e ≠ i) :
    C.localPrice fee (set w e v) i = C.localPrice fee w i := by
  funext d
  rw [C.assignment]
  simp [ne]

theorem edit [DecidableEq p.D] (w : p.D → Nat) (fee : Nat) (e : p.D) (v : Nat)
    [DecidableEq (C.D (C.host e))] :
    C.localPrice fee (set w e v) (C.host e) =
    set (C.localPrice fee w (C.host e)) (C.localDart e) v := by
  funext d
  have eq : (C.atChild (C.host e)).d d = e ↔ d = C.localDart e :=
    ⟨fun h => (C.atChild _).one _ _ (h.trans (C.place _).symm),
      fun h => by rw [h,C.place]⟩
  rw [C.assignment]
  simp [set,eq]

theorem project (small : Bounded p fee w) (i) {x y : C.V i} {m}
    (path : Walk (C.child i).graph (C.localPrice fee w i) x y m) :
    ∃ n ≤ m, Walk p.graph w ((C.atChild i).v x) ((C.atChild i).v y) n := by
  induction path with
  | nil => exact ⟨0,Nat.le_refl _,.nil _⟩
  | cons e _ ih =>
    obtain ⟨z,u,m⟩ := ih
    rw [(C.atChild _).head] at m
    rw [(C.atChild _).tail]
    exact ⟨_,Nat.add_le_add (C.always small i e) u,.cons _ m⟩

end Division
end Planar.QPiece
