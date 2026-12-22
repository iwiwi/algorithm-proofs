module
public import Planar.QIncidence
public import Planar.QEncoded

@[expose] public section

namespace Planar.QSettle
open Planar.QCircuit
variable {U V E : Type} {G : Graph V E} {w : E → Nat} {x y s : V} {a M : Nat}

def transpose (G : Graph V E) : Graph V E := ⟨G.head,G.tail⟩

theorem back (p : Walk G w x y a) : Walk (transpose G) w y x a := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    rw [Nat.add_comm]
    exact ih.append (.cons e (.nil _))

theorem dual (p : Exact G w x y (some a)) : Exact (transpose G) w y x (some a) :=
  ⟨back p.1,fun _ q => p.2 _ (back q)⟩

structure Covers (G : Graph V E) (f : U → V) : Prop where
  tail : ∀ e, ∃ i, f i = G.tail e
  head : ∀ e, ∃ i, f i = G.head e

variable {f : U → V} {δ : V → Nat}
theorem Covers.flip (C : Covers G f) : Covers (transpose G) f := ⟨C.head,C.tail⟩

theorem Covers.edge (C : Covers G f) (d : ∀ i, Exact G w s (f i) (some (δ (f i))))
    (e : E) : δ (G.head e) ≤ δ (G.tail e) + w e := by
  obtain ⟨i,p⟩ := C.tail e
  obtain ⟨j,q⟩ := C.head e
  have a := d i
  have b := d j
  rw [p] at a
  rw [q] at b
  exact b.2 _ (a.1.append (.cons e (.nil _)))

def fullProblem (G : Graph V E) (w : E → Nat) (f : U → V) (s : V) : Problem V E :=
  ⟨G,w,fun x => ∃ i, f i = x,fun x a => x = s ∧ a = 0⟩

noncomputable def whole (I : Index U M) (G : Graph V E) (w : E → Nat) (f : U → V) (s : V) :=
  labels I f (fullProblem G w f s)

theorem Covers.whole_ok (C : Covers G f) (I : Index U M) (zero : δ s = 0)
    (d : ∀ i, Exact G w s (f i) (some (δ (f i)))) (i : U) :
    whole I G w f s (f i) = some (δ (f i)) := by
  have t : Starts (fullProblem G w f s) s δ := by
    refine ⟨?_,fun _ => ⟨rfl,rfl⟩,?_,zero,C.edge d,?_⟩
    · rintro _ ⟨x,rfl⟩; exact (d x).1
    · rintro _ _ _ ⟨rfl,rfl⟩; exact Nat.le_of_eq zero
    · exact fun e no => False.elim (no (C.tail e))
  exact t.exact I f (fun _ h => h) ⟨i,rfl⟩

end Planar.QSettle

namespace Planar.QPiece
open Planar.QCircuit Planar.QCircuit.Layout Planar.QStage
variable {p : Piece} {m g pad cap fee : Nat} (c : p.A.Code pad cap) (w : p.D → Nat)

noncomputable def snap : Snapshot p.A p.face p.n p.h p.f :=
  ⟨c.weight w,p.distance (c.weight w),p.G,p.correct (c.weight w),c.canonical _⟩

theorem rise [DecidableEq p.D] (e : p.D) (z : Nat) (up : w e ≤ z) :
    Raise (snap c w) (snap c (set w e z)) e := by
  constructor
  · intro d
    change c.weight w d ≤ c.weight (set w e z) d
    simp only [Code.weight,set]
    split
    · subst d
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ up) _
    · exact Nat.le_refl _
  · intro d ne
    change c.weight w d = c.weight (set w e z) d
    simp [Code.weight,set,ne]

namespace Division
variable (C : Division p)

theorem link_cover : QSettle.Covers (C.union (noneShown p)) C.image :=
  ⟨fun e => ⟨C.src e,rfl⟩,fun e => ⟨C.dst e,rfl⟩⟩

noncomputable def forward (T : C.Link → Nat) :=
  QSettle.whole C.positions (C.union (noneShown p)) T C.image

noncomputable def backward (T : C.Link → Nat) :=
  QSettle.whole C.positions (QSettle.transpose (C.union (noneShown p))) T C.image

variable {C c w} {T : C.Link → Nat} {s : p.V}
    (ok : C.Encoded c (noneShown p) fee w T) (bound : Bounded p fee w)
include ok bound

theorem Encoded.forward (v : C.visible (noneShown p) s) (x : C.Occurrence) :
    C.forward T s (C.image x) = some ((snap c w).dist s (C.image x)) :=
  C.link_cover.whole_ok C.positions ((snap c w).model.E.zero s)
    (fun i => ok.correct bound v (C.shown i)) x

theorem Encoded.backward (v : C.visible (noneShown p) s) (x : C.Occurrence) :
    C.backward T s (C.image x) = some ((snap c w).dist (C.image x) s) :=
  C.link_cover.flip.whole_ok (δ:=fun z => (snap c w).dist z s) C.positions ((snap c w).model.E.zero s)
    (fun i => QSettle.dual (ok.correct bound (C.shown i) v)) x

end Division
end Planar.QPiece
