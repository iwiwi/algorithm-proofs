module
public import Reach.EligibleCount

@[expose] public section

/-! Parts of a contracting forest, with binary histories and names
given by actual original leaves. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}

def pin : VertexTree V → V
  | .leaf v => v
  | .fork _ c => pin (c false)

def rep (B : V → VertexTree V) (x : V) := pin (B x)
def cell (B : V → VertexTree V) (x : V) := (B x).set

def span (p : Ends V E) (L : List E) (a : Signal V) :=
  ∀ x y, a x = true → a y = true → Path (links p (active p (member L) a)) x y

structure Parts (p : Ends V E) (L : List E) (B : V → VertexTree V) (k : Nat) : Prop where
  inside : ∀ x, cell B x x = true
  same : ∀ x y, cell B x y = true → B y = B x
  valid : ∀ x, (B x).valid p (member L)
  conn : ∀ x, span p L (cell B x)
  height : ∀ x, (B x).height ≤ k

def Base (V : Type) := (VertexTree.leaf : V → VertexTree V)

theorem base (p : Ends V E) (L : List E) : Parts p L (Base V) 0 := by
  constructor
  · intro x; simp [cell,Base,VertexTree.set,unit]
  · intro x y h
    exact congrArg _ (of_decide_eq_true h : y = x)
  · intro x; exact True.intro
  · intro x y z h g
    rw [(of_decide_eq_true h : y = x), (of_decide_eq_true g : z = x)]
    exact .nil
  · intro x; exact Nat.le_refl _

theorem pin_in (v : VertexTree V) (h : v.valid p t) : v.set (pin v) = true := by
  induction v with
  | leaf v => simp [VertexTree.set,unit,pin]
  | fork a c ih =>
    rw [VertexTree.valid] at h
    exact h.1.subset false _ (ih false (h.2.2 false))

namespace Parts
variable (s : Parts p L B k)
include s

theorem here (x : V) : cell B x (rep B x) = true := pin_in _ (s.valid _)
theorem fix (x : V) : B (rep B x) = B x := s.same _ _ (s.here _)

theorem co : cell B x y = true ↔ B x = B y := by
  constructor
  · exact fun h => (s.same _ _ h).symm
  intro h
  unfold cell
  rw [h]; exact s.inside _

theorem eq : rep B x = rep B y ↔ B x = B y := by
  constructor
  · intro h; rw [← s.fix x,h,s.fix y]
  exact congrArg pin

theorem mark : cell B x y = true ↔ rep B x = rep B y := s.co.trans s.eq.symm

theorem eq_path (h : rep B x = rep B y) :
    Path (links p (member L)) x y :=
  (s.conn x _ _ (s.inside _) (s.mark.mpr h)).expand (by
    rintro _ _ ⟨e,v,m⟩; exact .edge ⟨e,v.1,m⟩)

end Parts

def qends (p : Ends V E) (B : V → VertexTree V) := relabel p (rep B)
def live (p : Ends V E) (L : List E) (B : V → VertexTree V) :=
  L.filter (fun e => decide (rep B (p e).1 ≠ rep B (p e).2))

theorem in_live : e ∈ live p L B ↔ e ∈ L ∧ rep B (p e).1 ≠ rep B (p e).2 := by
  simp [live]

theorem live_nd (nd : L.Nodup) : (live p L B).Nodup := nd.filter _

def exits (p : Ends V E) (L : List E) (B : V → VertexTree V) (x : V) :=
  star (qends p B) (rep B x) (live p L B)

def qdeg (p : Ends V E) (L : List E) (B : V → VertexTree V) :=
  deg (qends p B) (live p L B)

theorem in_exits (s : Parts p L B k) :
    e ∈ exits p L B x ↔ e ∈ L ∧ cut p (cell B x) e := by
  rw [exits,star_mem,in_live]
  simp only [cut,meets,qends,relabel]
  have g := s.mark (x:=x) (y:=(p e).1)
  have h := s.mark (x:=x) (y:=(p e).2)
  grind

end Reach.Pairs
