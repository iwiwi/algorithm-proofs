module

public import Diameter.StarResidual

@[expose] public section

namespace Diameter.Polygon

open Cluster Planar.QCircuit

variable {V D F : Type} {B : Disk V D F} {t : B.A.Tree} {a b c : Nat}

def Rooted (B : Disk V D F) (a : Nat) (t : B.A.Tree) :=
  t.root = B.site a ∧
    ∀ v, v ≠ t.root → ∃ k, B.G (t.parent v) v k ∧
      B.δ (B.site a) v = B.δ (B.site a) (t.parent v) + k

theorem Rooted.initial (root : Rooted B a t) (ab : a < b) (bc : b < c) (cm : c < B.m) :
    Initial t (B.paint (three a b c) a b) := by
  have S := three_live ab bc cm
  constructor
  · rw [root.1,Disk.paint,dye_a]
    exact B.owns S (.inl rfl)
  intro v ne hit
  obtain ⟨k,g,tight⟩ := root.2 v ne
  rw [Disk.paint,dye_a] at hit ⊢
  exact (cells B.δ B.site S).along_path B.dist hit (.one g) tight

/-- Endpoints in the primal graph of a dart on the cotree. -/
abbrev Ends (D V : Type) := D → Meter (V × V)

def signed (q : Ancestors V) (color : V → Meter Tint) (ends : Ends D V) (d : D) : Meter Int :=
  let e := ends d
  let a := color e.out.1
  let b := color e.out.2
  let p := integrate q color e.out.1
  let r := integrate q color e.out.2
  ⟨Tint.jump a.out b.out + (p.out-r.out),e.work+a.work+b.work+p.work+r.work+1⟩

def EndData (B : Disk V D F) (ends : Ends D V) (fee : Nat) :=
  ∀ d, (ends d).out = (B.A.vertex d,B.A.End d) ∧ (ends d).work ≤ fee

def signedCost (h fee : Nat) := signalCost h (6*fee+8)+fee

variable {h fee : Nat} {q : Ancestors V} {ends : Ends D V} {w : Scores V}
  [DecidableEq V]

theorem signed_spec (near : EndData B ends fee) (data : B.Available w fee)
    (root : Rooted B a t) (idx : Indexed t q h (6*fee+8))
    (ab : a < b) (bc : b < c) (cm : c < B.m) :
    let ω := signal B.A (B.paint (three a b c) a b)
    reads (signed q (tint w a b c) ends) (residual B.A (treeSum t ω) ω)
      (signedCost h fee) := by
  intro ω d
  have init := root.initial ab bc cm
  have service := Disk.tint_spec data ab bc cm
  obtain ⟨ep,ce⟩ := near d
  obtain ⟨x,cx⟩ := service (B.A.vertex d)
  obtain ⟨y,cy⟩ := service (B.A.End d)
  obtain ⟨lx,wx⟩ := integrate_spec init idx service (B.A.vertex d)
  obtain ⟨ly,wy⟩ := integrate_spec init idx service (B.A.End d)
  simp only [signed,ep,x,y,lx,ly,signedCost,signalCost]
  exact ⟨rfl,by omega⟩

end Diameter.Polygon
