module

public import Diameter.Cotree

@[expose] public section

/-!
# Three connected colors with a prescribed outer order

Two rim transitions and all monochrome edges contain a spanning tree.
Charge an interior changing dart to its face if it points to the parent
in the complementary tree. At most one changing dart per bounded face
can be charged that way. This bounds the total number of tricolor faces.
-/

namespace Diameter

open Planar.QCircuit
open scoped Classical

inductive Tint
  | a | b | c
  deriving DecidableEq, Repr

namespace Tint

def jump : Tint → Tint → Int
  | a,b => 1
  | b,a => -1
  | _,_ => 0

theorem flip (x y : Tint) : jump y x = -jump x y := by
  cases x <;> cases y <;> decide

theorem still (x : Tint) : jump x x = 0 := by cases x <;> rfl

theorem three (x y z : Tint) :
    jump x y + jump y z + jump z x ≠ 0 ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  cases x <;> cases y <;> cases z <;> decide

end Tint

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {n h f : Nat} {col : V → Tint} {out : F}

def changes (A : Layout V D) (col : V → Tint) (d : D) :=
  col (A.vertex d) ≠ col (A.End d)

def signal (A : Layout V D) (col : V → Tint) (d : D) :=
  Tint.jump (col (A.vertex d)) (col (A.End d))

theorem changes_flip (ok : A.Valid face) (col : V → Tint) (d : D) :
    changes A col (A.rev d) ↔ changes A col d := by
  simp only [changes,Layout.End,ok.dual,ne_comm]

theorem signal_skew (ok : A.Valid face) (col : V → Tint) :
    Skew A (signal A col) := by
  intro d
  unfold signal Layout.End
  rw [ok.dual,Tint.flip]

/-- Exactly three cyclically oriented changing darts on the exterior. -/
structure Rim (A : Layout V D) (face : D → F) (col : V → Tint) (out : F) where
  ab : D
  bc : D
  ca : D
  at_ab : face ab = out
  at_bc : face bc = out
  at_ca : face ca = out
  from_ab : col (A.vertex ab) = .a
  to_ab : col (A.End ab) = .b
  from_bc : col (A.vertex bc) = .b
  to_bc : col (A.End bc) = .c
  from_ca : col (A.vertex ca) = .c
  to_ca : col (A.End ca) = .a
  only : ∀ d, face d = out → changes A col d → d = ab ∨ d = bc ∨ d = ca

structure Triangle (A : Layout V D) (face : D → F) (u : F) where
  x : D
  y : D
  z : D
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  fx : face x = u
  fy : face y = u
  fz : face z = u
  dxy : A.End x = A.vertex y
  dyz : A.End y = A.vertex z
  dzx : A.End z = A.vertex x
  cover : ∀ d, face d = u → d = x ∨ d = y ∨ d = z

def Tricolor (A : Layout V D) (face : D → F) (col : V → Tint) (u : F) :=
  ∀ d, face d = u → changes A col d

theorem Triangle.sum {u : F} (t : Triangle A face u) (I : Index D h) (w : D → Int) :
    around I face w u = w t.x + w t.y + w t.z := by
  unfold around
  rw [sum_triple I _ t.xy t.xz t.yz]
  · simp [t.fx,t.fy,t.fz]
  intro d dx dy dz
  have ne : face d ≠ u :=
    fun eq => (t.cover d eq).elim dx (fun e => e.elim dy dz)
  simp [ne]

theorem Triangle.detect {u : F} (t : Triangle A face u) (I : Index D h) (col : V → Tint) :
    around I face (signal A col) u ≠ 0 ↔ Tricolor A face col u := by
  rw [t.sum]
  unfold signal
  rw [t.dxy,t.dyz,t.dzx,Tint.three]
  constructor
  · rintro ⟨xy,xz,yz⟩ d hd
    rcases t.cover d hd with rfl|rfl|rfl
    · unfold changes; rw [t.dxy]; exact xy
    · unfold changes; rw [t.dyz]; exact yz
    · unfold changes; rw [t.dzx]; exact Ne.symm xz
  · intro all
    have hx := all t.x t.fx
    have hy := all t.y t.fy
    have hz := all t.z t.fz
    unfold changes at hx hy hz
    rw [t.dxy] at hx
    rw [t.dyz] at hy
    rw [t.dzx] at hz
    exact ⟨hx,Ne.symm hz,hy⟩

namespace Rim

variable (R : Rim A face col out)

theorem diff₁ : R.ab ≠ R.bc := by
  intro eq
  have := R.from_ab
  rw [eq, R.from_bc] at this
  contradiction

theorem diff₂ : R.ab ≠ R.ca := by
  intro eq
  have := R.from_ab
  rw [eq, R.from_ca] at this
  contradiction

theorem diff₃ : R.bc ≠ R.ca := by
  intro eq
  have := R.from_bc
  rw [eq, R.from_ca] at this
  contradiction

theorem sum (I : Index D h) (w : D → Int) (zero : ∀ d, ¬changes A col d → w d = 0) :
    around I face w out = w R.ab + w R.bc + w R.ca := by
  unfold around
  rw [sum_triple I _ R.diff₁ R.diff₂ R.diff₃]
  · simp [R.at_ab,R.at_bc,R.at_ca]
  intro d dx dy dz
  split
  · rename_i hd
    exact zero d fun change => (R.only d hd change).elim dx (fun e => e.elim dy dz)
  · rfl

include R in
theorem signal_out (I : Index D h) : around I face (signal A col) out = 1 := by
  rw [R.sum]
  · simp [signal,R.from_ab,R.to_ab,R.from_bc,R.to_bc,R.from_ca,R.to_ca,Tint.jump]
  · intro d nc
    have eq := Classical.byContradiction (fun ne => nc ne)
    unfold signal
    rw [eq, Tint.still]

/-- Two rim edges and the monochromatic edges. -/
def allowed (d : D) := ¬changes A col d ∨ A.Edge d R.ab ∨ A.Edge d R.bc

theorem symmetric (ok : A.Valid face) : A.Sym R.allowed := by
  intro d
  have go (x) (h : R.allowed x) : R.allowed (A.rev x) := by
    rcases h with left | ab | bc
    · exact .inl fun e => left ((changes_flip ok col _).mp e)
    · exact .inr (.inl (ab.rep ok))
    · exact .inr (.inr (bc.rep ok))
  exact ⟨go d, fun h => by have := go _ h; rwa [ok.dual] at this⟩

theorem spanning (ok : A.Valid face) (cells : ∀ i, A.Connected (fun x => col x = i)) :
    A.Spans R.allowed := by
  intro Q step x y qx
  have both (d) (allow : R.allowed d) : Q (A.vertex d) = Q (A.End d) := by
    apply propext
    refine ⟨step _ allow,?_⟩
    have reverse := step _ ((R.symmetric ok d).mp allow)
    rwa [ok.dual] at reverse
  have same (u v i) (hu : col u = i) (hv : col v = i) : Q u = Q v :=
    cells i Q (fun d l r => both _ (.inl fun diff => diff (l.trans r.symm))) _ _ hu hv
  have ab := both R.ab (.inr (.inl (.inl rfl)))
  have bc := both R.bc (.inr (.inr (.inl rfl)))
  have all (u) : Q u = Q (A.End R.ab) := by
    cases h : col u with
    | a => exact (same _ _ _ h R.from_ab).trans ab
    | b => exact same _ _ _ h R.to_ab
    | c => exact (same _ _ _ h R.to_bc).trans (bc.symm.trans (same _ _ _ R.from_bc R.to_ab))
  exact Eq.mp ((all x).trans (all y).symm) qx

end Rim
end Diameter
