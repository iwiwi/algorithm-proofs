module

public import Diameter.Machine.BatchOps
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-!
# Tagged constructors and their payloads

The representation of a recursive field uses the same parameter
relations at every level. This makes its cost independent of the
height of the stored tree when inspected one constructor at a time.
-/

realize_record Bid

namespace Planar.QCircuit.Layout.Phase

def encoding : Phase → Word → Prop
  | .size, v =>
    v.left = Word.number 0 ∧ True
  | .marks, v =>
    v.left = Word.number 1 ∧ True
  | .holes, v =>
    v.left = Word.number 2 ∧ True

def machineShape : Shape (Phase) := Shape.base encoding

end Planar.QCircuit.Layout.Phase

namespace Diameter.Tour

def encoding : Tour → Word → Prop
  | .empty, v =>
    v.left = Word.number 0 ∧ True
  | .node x0 x1 x2, v =>
    v.left = Word.number 1 ∧
    (Shape.option Bid.machineShape).atGrade 0 x0 (v.right.atPos 0) ∧
    encoding  x1 (v.right.atPos 1) ∧
    encoding  x2 (v.right.atPos 2) ∧ True

def machineShape : Shape (Tour) := Shape.base encoding

end Diameter.Tour

namespace Diameter.Rope

def encoding : Rope → Word → Prop
  | .leaf x0, v =>
    v.left = Word.number 0 ∧
    Shape.int.atGrade 0 x0 (v.right.atPos 0) ∧ True
  | .fork x0 x1 x2 x3, v =>
    v.left = Word.number 1 ∧
    Shape.int.atGrade 0 x0 (v.right.atPos 0) ∧
    Shape.nat.atGrade 0 x1 (v.right.atPos 1) ∧
    encoding  x2 (v.right.atPos 2) ∧
    encoding  x3 (v.right.atPos 3) ∧ True

def machineShape : Shape (Rope) := Shape.base encoding

end Diameter.Rope

namespace Diameter.Polygon.Tree

def encoding : Tree → Word → Prop
  | .leaf, v =>
    v.left = Word.number 0 ∧ True
  | .fork x0 x1 x2, v =>
    v.left = Word.number 1 ∧
    Shape.nat.atGrade 0 x0 (v.right.atPos 0) ∧
    encoding  x1 (v.right.atPos 1) ∧
    encoding  x2 (v.right.atPos 2) ∧ True

def machineShape : Shape (Tree) := Shape.base encoding

end Diameter.Polygon.Tree

namespace Diameter.Polygon.Move

def encoding : Move → Word → Prop
  | .finish, v =>
    v.left = Word.number 0 ∧ True
  | .fromGreen x0 x1 x2, v =>
    v.left = Word.number 1 ∧
    Shape.nat.atGrade 0 x0 (v.right.atPos 0) ∧
    Polygon.Tree.machineShape.atGrade 0 x1 (v.right.atPos 1) ∧
    (Shape.list (Shape.prod Shape.nat Polygon.Tree.machineShape)).atGrade 0 x2 (v.right.atPos 2) ∧ True
  | .fromRed x0 x1 x2, v =>
    v.left = Word.number 2 ∧
    Shape.nat.atGrade 0 x0 (v.right.atPos 0) ∧
    Polygon.Tree.machineShape.atGrade 0 x1 (v.right.atPos 1) ∧
    (Shape.list (Shape.prod Shape.nat Polygon.Tree.machineShape)).atGrade 0 x2 (v.right.atPos 2) ∧ True

def machineShape : Shape (Move) := Shape.base encoding

end Diameter.Polygon.Move

namespace Diameter.Tint

def encoding : Tint → Word → Prop
  | .a, v =>
    v.left = Word.number 0 ∧ True
  | .b, v =>
    v.left = Word.number 1 ∧ True
  | .c, v =>
    v.left = Word.number 2 ∧ True

def machineShape : Shape (Tint) := Shape.base encoding

end Diameter.Tint

namespace Diameter.Sides.Side

def encoding : Side → Word → Prop
  | .one, v =>
    v.left = Word.number 0 ∧ True
  | .two, v =>
    v.left = Word.number 1 ∧ True
  | .three, v =>
    v.left = Word.number 2 ∧ True

def machineShape : Shape (Side) := Shape.base encoding

end Diameter.Sides.Side

namespace Diameter.Probe.Dart

def encoding (D : Type) (rD : D → Word → Prop) : Dart D → Word → Prop
  | .old x0, v =>
    v.left = Word.number 0 ∧
    rD x0 (v.right.atPos 0) ∧ True
  | .toX x0, v =>
    v.left = Word.number 1 ∧
    rD x0 (v.right.atPos 0) ∧ True
  | .toY x0, v =>
    v.left = Word.number 2 ∧
    rD x0 (v.right.atPos 0) ∧ True
  | .fromX x0, v =>
    v.left = Word.number 3 ∧
    rD x0 (v.right.atPos 0) ∧ True
  | .fromY x0, v =>
    v.left = Word.number 4 ∧
    rD x0 (v.right.atPos 0) ∧ True

def machineShape (D : Type) (rD : Shape D) : Shape (Dart D) where
  atGrade k := encoding D (rD.atGrade k)
  up := by
    intro a b x v le h
    induction x generalizing v with
    | old x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rD.up le h.2.1,trivial⟩
    | toX x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rD.up le h.2.1,trivial⟩
    | toY x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rD.up le h.2.1,trivial⟩
    | fromX x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rD.up le h.2.1,trivial⟩
    | fromY x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rD.up le h.2.1,trivial⟩

end Diameter.Probe.Dart

namespace Diameter.Fan.Arc

def encoding (D B : Type) (m : Nat) (rD : D → Word → Prop) (rB : B → Word → Prop) : Arc D B m → Word → Prop
  | .old x0, v =>
    v.left = Word.number 0 ∧
    rD x0 (v.right.atPos 0) ∧ True
  | .mid x0, v =>
    v.left = Word.number 1 ∧
    rB x0 (v.right.atPos 0) ∧ True
  | .up x0, v =>
    v.left = Word.number 2 ∧
    rB x0 (v.right.atPos 0) ∧ True
  | .cross x0, v =>
    v.left = Word.number 3 ∧
    (Shape.fin m).atGrade 0 x0 (v.right.atPos 0) ∧ True
  | .down x0, v =>
    v.left = Word.number 4 ∧
    (Shape.fin m).atGrade 0 x0 (v.right.atPos 0) ∧ True
  | .rim x0, v =>
    v.left = Word.number 5 ∧
    (Shape.fin m).atGrade 0 x0 (v.right.atPos 0) ∧ True
  | .forward x0, v =>
    v.left = Word.number 6 ∧
    (Shape.fin m).atGrade 0 x0 (v.right.atPos 0) ∧ True

def machineShape (D B : Type) (m : Nat) (rD : Shape D) (rB : Shape B) : Shape (Arc D B m) where
  atGrade k := encoding D B m (rD.atGrade k) (rB.atGrade k)
  up := by
    intro a b x v le h
    induction x generalizing v with
    | old x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rD.up le h.2.1,trivial⟩
    | mid x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rB.up le h.2.1,trivial⟩
    | up x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rB.up le h.2.1,trivial⟩
    | cross x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,h.2.1,trivial⟩
    | down x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,h.2.1,trivial⟩
    | rim x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,h.2.1,trivial⟩
    | forward x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,h.2.1,trivial⟩

end Diameter.Fan.Arc

namespace Diameter.Trie

def encoding (A : Type) (rA : A → Word → Prop) : Trie A → Word → Prop
  | .empty, v =>
    v.left = Word.number 0 ∧ True
  | .node x0 x1 x2, v =>
    v.left = Word.number 1 ∧
    rA x0 (v.right.atPos 0) ∧
    encoding A rA x1 (v.right.atPos 1) ∧
    encoding A rA x2 (v.right.atPos 2) ∧ True

def machineShape (A : Type) (rA : Shape A) : Shape (Trie A) where
  atGrade k := encoding A (rA.atGrade k)
  up := by
    intro a b x v le h
    induction x generalizing v with
    | empty =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,trivial⟩
    | node x0 x1 x2 e1 e2 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rA.up le h.2.1,e1 h.2.2.1,e2 h.2.2.2.1,trivial⟩

end Diameter.Trie

namespace Diameter.Range.Tree

def encoding (A : Type) (rA : A → Word → Prop) : Tree A → Word → Prop
  | .nil, v =>
    v.left = Word.number 0 ∧ True
  | .node x0 x1 x2, v =>
    v.left = Word.number 1 ∧
    rA x0 (v.right.atPos 0) ∧
    encoding A rA x1 (v.right.atPos 1) ∧
    encoding A rA x2 (v.right.atPos 2) ∧ True

def machineShape (A : Type) (rA : Shape A) : Shape (Tree A) where
  atGrade k := encoding A (rA.atGrade k)
  up := by
    intro a b x v le h
    induction x generalizing v with
    | nil =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,trivial⟩
    | node x0 x1 x2 e1 e2 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rA.up le h.2.1,e1 h.2.2.1,e2 h.2.2.2.1,trivial⟩

end Diameter.Range.Tree

namespace Diameter.Climb.Route

def encoding (V : Type) (rV : V → Word → Prop) : Route V → Word → Prop
  | .empty, v =>
    v.left = Word.number 0 ∧ True
  | .one x0, v =>
    v.left = Word.number 1 ∧
    rV x0 (v.right.atPos 0) ∧ True
  | .node x0 x1 x2, v =>
    v.left = Word.number 2 ∧
    Shape.nat.atGrade 0 x0 (v.right.atPos 0) ∧
    encoding V rV x1 (v.right.atPos 1) ∧
    encoding V rV x2 (v.right.atPos 2) ∧ True

def machineShape (V : Type) (rV : Shape V) : Shape (Route V) where
  atGrade k := encoding V (rV.atGrade k)
  up := by
    intro a b x v le h
    induction x generalizing v with
    | empty =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,trivial⟩
    | one x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rV.up le h.2.1,trivial⟩
    | node x0 x1 x2 e1 e2 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,h.2.1,e1 h.2.2.1,e2 h.2.2.2.1,trivial⟩

end Diameter.Climb.Route

namespace Diameter.Envelope.Tree

def encoding (X A : Type) (rX : X → Word → Prop) (rA : A → Word → Prop) : Tree X A → Word → Prop
  | .leaf x0, v =>
    v.left = Word.number 0 ∧
    rX x0 (v.right.atPos 0) ∧ True
  | .node x0 x1 x2 x3, v =>
    v.left = Word.number 1 ∧
    Shape.nat.atGrade 0 x0 (v.right.atPos 0) ∧
    rA x1 (v.right.atPos 1) ∧
    encoding X A rX rA x2 (v.right.atPos 2) ∧
    encoding X A rX rA x3 (v.right.atPos 3) ∧ True

def machineShape (X A : Type) (rX : Shape X) (rA : Shape A) : Shape (Tree X A) where
  atGrade k := encoding X A (rX.atGrade k) (rA.atGrade k)
  up := by
    intro a b x v le h
    induction x generalizing v with
    | leaf x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rX.up le h.2.1,trivial⟩
    | node x0 x1 x2 x3 e2 e3 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,h.2.1,rA.up le h.2.2.1,e2 h.2.2.2.1,e3 h.2.2.2.2.1,trivial⟩

end Diameter.Envelope.Tree

namespace Diameter.TimeLine.Book

def encoding (A : Type) (rA : A → Word → Prop) : Book A → Word → Prop
  | .leaf x0, v =>
    v.left = Word.number 0 ∧
    rA x0 (v.right.atPos 0) ∧ True
  | .branch x0 x1 x2, v =>
    v.left = Word.number 1 ∧
    Shape.nat.atGrade 0 x0 (v.right.atPos 0) ∧
    encoding A rA x1 (v.right.atPos 1) ∧
    encoding A rA x2 (v.right.atPos 2) ∧ True

def machineShape (A : Type) (rA : Shape A) : Shape (Book A) where
  atGrade k := encoding A (rA.atGrade k)
  up := by
    intro a b x v le h
    induction x generalizing v with
    | leaf x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rA.up le h.2.1,trivial⟩
    | branch x0 x1 x2 e1 e2 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,h.2.1,e1 h.2.2.1,e2 h.2.2.2.1,trivial⟩

end Diameter.TimeLine.Book

namespace Diameter.Cluster.Plan

def encoding (D F : Type) (rD : D → Word → Prop) (rF : F → Word → Prop) : Plan D F → Word → Prop
  | .leaf x0, v =>
    v.left = Word.number 0 ∧
    rF x0 (v.right.atPos 0) ∧ True
  | .branch x0 x1 x2, v =>
    v.left = Word.number 1 ∧
    Rows rD x0 (v.right.atPos 0).list ∧
    encoding D F rD rF x1 (v.right.atPos 1) ∧
    encoding D F rD rF x2 (v.right.atPos 2) ∧ True

def machineShape (D F : Type) (rD : Shape D) (rF : Shape F) : Shape (Plan D F) where
  atGrade k := encoding D F (rD.atGrade k) (rF.atGrade k)
  up := by
    intro a b x v le h
    induction x generalizing v with
    | leaf x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rF.up le h.2.1,trivial⟩
    | branch x0 x1 x2 e1 e2 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,h.2.1.weaken (fun _ _ => rD.up le),e1 h.2.2.1,e2 h.2.2.2.1,trivial⟩

end Diameter.Cluster.Plan

namespace Planar.QCircuit.Layout.Region.Ray

def encoding (V D F : Type) (L : Layout V D) (face : D → F) (r : L.Region face)
    (_rV : V → Word → Prop) (rD : D → Word → Prop) (_rF : F → Word → Prop) : Ray r → Word → Prop
  | .edge x0, v =>
    v.left = Word.number 0 ∧
    rD x0 (v.right.atPos 0) ∧ True
  | .up x0, v =>
    v.left = Word.number 1 ∧
    rD x0.val (v.right.atPos 0) ∧ True
  | .down x0, v =>
    v.left = Word.number 2 ∧
    rD x0.val (v.right.atPos 0) ∧ True

def machineShape (V D F : Type) (L : Layout V D) (face : D → F) (r : L.Region face) (rV : Shape V) (rD : Shape D) (rF : Shape F) : Shape (Ray r) where
  atGrade k := encoding V D F L face r (rV.atGrade k) (rD.atGrade k) (rF.atGrade k)
  up := by
    intro a b x v le h
    induction x generalizing v with
    | edge x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rD.up le h.2.1,trivial⟩
    | up x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rD.up le h.2.1,trivial⟩
    | down x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rD.up le h.2.1,trivial⟩

end Planar.QCircuit.Layout.Region.Ray
