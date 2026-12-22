module
public import Reach.WeldShift

@[expose] public section

/-! Composition along disjoint interiors, with one arbitrary list of connecting arcs. The list of children can be empty. -/
namespace Reach.Weld
open Alg Signs Sweeps Contours Flux Tape
variable {E F X : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {j : Dart E → Nat} {L : List E} {i : F → F}
  {a b : Signal Nat} {k K z y : Signal E} {D : PredV (Dart E)}
  {f : Nat → Bool} {v : Bool} {S P : Bay.Sheet} {W M : Mesh} {l : List Arc}
  {H G : Net Nat} {x w : Sheet Nat} {T U : PredV Nat} {A : X → Signal Nat}

variable {Z Q : X → Net Nat} {B : X → PredV Nat} {R : X → Mesh} {M : List Mesh}

def bundle (H : Net Nat) (Z : X → Net Nat) : Option X → Net Nat
  | none => H
  | some i => Z i
def zones (U : PredV Nat) (B : X → PredV Nat) : Option X → PredV Nat
  | none => U
  | some i => B i

def Near (H : Net Nat) (U : PredV Nat) := ∀ x y, H x y → U x.1 ∧ U y.1

theorem cover (e : Near H U) (h : ∀ i, Near (Z i) (B i))
    (d : ∀ i j x, B i x → B j x → i = j) :
    Cover (bundle H Z) (fun i => liftSet (zones U B i)) (liftSet U) := by
  constructor
  · intro i; cases i
    · exact e
    exact h _
  intro i j x a b
  cases i
  · exact .inr a
  cases j
  · exact .inr b
  exact .inl (congrArg some (d _ _ _ a b))

theorem bundles (e : Near H U) (s : Sym H) (h : ∀ i, Near (Z i) (B i))
    (g : ∀ i, Near (Q i) (B i)) (d : ∀ i j x, B i x → B j x → i = j)
    (a : ∀ i, Cert (Z i) (Q i) U) :
    Cert (join (bundle H Z)) (join (bundle H Q)) U := by
  apply glue (cover e h d) (cover e g d)
  intro i
  cases i; exact Cert.identical s U
  exact a _

theorem joined (h : ∀ W, W ∈ M ↔ ∃ i, R i = W) (l : List Arc) :
    join (bundle (graph l) (fun i => net (R i))) = Sockets.union l M := by
  funext x y; apply propext
  constructor
  · rintro ⟨_|i,e⟩
    · exact .inl e
    exact .inr ⟨_,(h _).mpr ⟨i,rfl⟩,e⟩
  rintro (e|⟨W,m,g⟩)
  · exact ⟨none,e⟩
  obtain ⟨i,rfl⟩ := (h _).mp m
  exact ⟨some i,g⟩

theorem pure (e : Near H Sockets.real) (h : ∀ i, Near (Z i) Sockets.real) :
    Sockets.Pure (join (bundle H Z)) := by
  rintro x y ⟨_|i,t⟩
  · exact e _ _ t
  exact h i _ _ t

theorem Near.sub (e : Near H U) (s : ∀ x, U x → T x) : Near H T :=
  fun _ _ a => ⟨s _ (e _ _ a).1,s _ (e _ _ a).2⟩

theorem Holds.enlarge {V : PredV Nat} (h : Holds G T W) (e : Near G U) (z : ∀ x, U x → V x → T x) :
    Cert G (net W) V :=
  h.cert.extend
    (fun _ _ a => ⟨z _ (e _ _ a).1,z _ (e _ _ a).2⟩)
    (fun _ _ a => ⟨fun _ => (h.tips a).1,fun _ => (h.tips a).2⟩)

end Reach.Weld
