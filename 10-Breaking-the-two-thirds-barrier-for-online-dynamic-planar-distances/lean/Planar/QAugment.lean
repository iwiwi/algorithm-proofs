module
public import Planar.QFace
public import Planar.QCap

@[expose] public section

/-! The topology derived from the input. No price, auxiliary face array
    or order choices are used. A face center is addressed by a canonical
    dart. The typed vertex count omits unused addresses. -/
namespace Planar.QAugment
open Planar.Target Planar.QCircuit Planar.QSplit Planar.QCap

variable {n m k : Nat} (g : Map n m k)

def ports (r : Nat) : Index (Dart r) (r*2) := (Index.fin r).times Index.bool

abbrev Names := QFace.Representatives (ports (m+k)) (original g).next

def root (d : Dart (m+k)) := QFace.label (ports (m+k)) (original g).next d

theorem root_same (ok : spherical g) (d : Dart (m+k)) : root g (root g d) = root g d := by
  obtain ⟨_,_,⟨s⟩⟩ := input_sphere g ok
  exact (QFace.agree (ports _) s.regions _ _).mpr
    ((s.regions.iff _ _).mpr (QFace.member _ _ d)).symm

def name (ok : spherical g) (d : Dart (m+k)) : Names g :=
  ⟨root g d,root_same g ok d⟩

theorem relabel (ok : spherical g) :
    ∃ f, Nonempty ((original g).Sphere (name g ok) n ((m+k)*2) f) := by
  obtain ⟨f,a,⟨s⟩⟩ := input_sphere g ok
  have o := QFace.label_orbits (ports _) s.regions
  exact ⟨f,⟨⟨{s.toValid with regions := o}, Index.fin n,ports _,
    QFace.enum (ports _) s.faces s.regions,s.euler⟩⟩⟩

abbrev Corner (r : Nat) := Part (Dart r)
abbrev Incidence (r : Nat) := Ray (Corner r)
abbrev Node := Point (Fin n ⊕ Dart (m+k)) (Corner (m+k)) (Names g)

/-- Invert the original permutation. The two internal predecessors
    after subdivision are known without a scatter. -/
def before := (ports (m+k)).pre (original g).next

def previous : Corner (m+k) → Corner (m+k)
  | .start d => .stop (before g d)
  | .mid d => .start d
  | .stop d => .mid d

theorem inverse (ok : spherical g) :
    Inverse (original g).split.next (previous g) := by
  obtain ⟨_,⟨s⟩⟩ := relabel g ok
  have h : Inverse (original g).next (before g) := (ports _).pre_ok s.regions
  have a (d) : (original g).split.next (Part.start d) = Part.mid d := by
    simp [Layout.next,Layout.split,s.dual]
  have b (d) : (original g).split.next (Part.mid d) = Part.stop d := by
    simp [Layout.next,Layout.split,s.dual]
  have c (d) : (original g).split.next (Part.stop d) =
      Part.start ((original g).next d) := rfl
  constructor <;> intro p <;> cases p <;> simp [a,b,c,previous,h.left,h.right]

def plane (ok : spherical g) : Layout (Node g) (Incidence (m+k)) :=
  cap (original g).split (name g ok ∘ Part.ribbon) (previous g)

def region : Incidence (m+k) → Part (Corner (m+k)) :=
  triangles (original g).split (previous g)

theorem sizes (ok : spherical g) :
    Nonempty ((plane g ok).Sphere (region g) (9*(m+k)+2) (54*(m+k)) (18*(m+k))) := by
  obtain ⟨_,⟨s⟩⟩ := relabel g ok
  have t := QCap.sphere (Layout.sphere_split s) (inverse g ok)
  have := s.euler
  exact ⟨⟨t.toValid,t.vertices.cast (by omega),t.darts.cast (by omega),
    t.faces.cast (by omega),by omega⟩⟩

theorem valid (ok : spherical g) : (plane g ok).Valid (region g) := by
  obtain ⟨t⟩ := sizes g ok
  exact t.toValid

theorem simple (ok : spherical g) : (plane g ok).Simple := by
  obtain ⟨_,⟨s⟩⟩ := relabel g ok
  exact QCap.simple (Layout.valid_split s.toValid) (inverse g ok)
    (Layout.split_simple s.toValid) (Layout.no_bigon s.toValid)

theorem triangular (ok : spherical g) (d : Incidence (m+k)) :
    let u := (plane g ok).next
    u (u (u d)) = d ∧ u d ≠ d ∧ u (u d) ≠ d := by
  obtain ⟨_,⟨s⟩⟩ := relabel g ok
  let A := plane g ok
  have thr (x) : A.next (A.next (A.next x)) = x :=
    QCap.three (Layout.valid_split s.toValid) (inverse g ok) _
  have ne : A.next d ≠ d := by
    intro eq
    have h : A.vertex (A.next d) = A.vertex (A.rev d) := (valid g ok).stars.fixed _
    rw [eq] at h
    exact (simple g ok).1 _ h
  exact ⟨thr d,ne,fun e => ne ((congrArg A.next e.symm).trans (thr d))⟩

def embed : Vertex (Fin n) (Fin (m+k)) → Node g
  | .old v => .old (.inl v)
  | .peg r side => .old (.inr (r,side))

theorem embedding (x y : Vertex (Fin n) (Fin (m+k))) (eq : embed g x = embed g y) : x = y := by
  cases x <;> cases y <;> simp [embed] at eq ⊢ <;> assumption

def arc (k : Nat) (u : Part (Fin m)) : Incidence (m+k) :=
  .edge (u.map (fun i => (Fin.castAdd k i,false)))

theorem location {x y : Part (Fin m)} (eq : arc k x = arc k y) : x = y := by
  cases x <;> cases y <;> simp [arc,Part.map] at eq ⊢ <;> exact Fin.ext (congrArg (@Fin.val (m+k)) eq)

theorem tail (ok : spherical g) (p : Part (Fin m)) :
    (plane g ok).vertex (arc k p) = embed g ((subdivide g).tail p) := by
  cases p <;> rfl

theorem head (ok : spherical g) (p : Part (Fin m)) :
    (plane g ok).vertex ((plane g ok).rev (arc k p)) =
    embed g ((subdivide g).head p) := by
  cases p <;> rfl

end Planar.QAugment
