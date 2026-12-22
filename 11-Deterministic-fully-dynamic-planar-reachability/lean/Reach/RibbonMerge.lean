module
public import Reach.Patchwork

@[expose] public section

/-! End of the two-circle combination proof. Each child offers either a
trivial cover or one with two selected closing gaps. The requested
choices can be found without inspecting a physical edge. The output
includes a fresh set of voltage witnesses for the next combination. -/
namespace Reach.Ribbons
open Flux Words Signs Contours
variable {I H X F B E V : Type} {g : Trace I H X F B} {r : Route g}
  {u : Splice r E} {p : Ends V E} {L : List E} {a : Partition u L}
  {A C : I → PredV V} {U : PredV V} {D : I → Rel V}
  {s : Signal (Sum B H)}

def uses (P : Net V) (A : PredV V) :=
  ∀ x y, P x y → A x.1 ∧ A y.1

def apart (A : I → PredV V) (U : PredV V) :=
  ∀ i j x, A i x → A j x → i = j ∨ U x

theorem support_cover {P : I → Net V} (used : ∀ i, uses (P i) (A i))
    (diff : apart A U) : Cover P (fun i => liftSet (A i)) (liftSet U) :=
  ⟨used,fun i j x => diff i j x.1⟩

variable [DecidableEq X]

structure Saved (p : Ends V E) (a : Partition u L) (s : Signal (Sum B H))
    (U A C : PredV V) (D : Rel V) (i : I)
    (P Q : Net V) (z : Signal E) : Prop where
  paint : Painted a s i z
  real : uses P A
  code : uses Q C
  net : plain P = D
  respects : Respects P (a.part i) p z
  implements : Cert P Q U

def Store (p : Ends V E) (a : Partition u L) (U : PredV V) (A C : I → PredV V)
    (D : I → Rel V) :=
  ∀ i s, pairOnly (Picks g s i) → ∃ P Q z, Saved p a s U (A i) (C i) (D i) i P Q z

theorem request (stored : Store p a U A C D) (h : ∀ i, pairOnly (Picks g s i)) :
    ∃ (P Q : I → Net V) (z : I → Signal E), ∀ i, Saved p a s U (A i) (C i) (D i) i (P i) (Q i) (z i) := by
  have claim (i) := stored i s (h i)
  have second (i) := Classical.choose_spec (claim i)
  have third (i) := Classical.choose_spec (second i)
  exact ⟨fun i => Classical.choose (claim i),fun i => Classical.choose (second i),
    fun i => Classical.choose (third i),fun i => Classical.choose_spec (third i)⟩

end Reach.Ribbons

namespace Reach.Ribbons
open Flux Words Signs Contours
variable {I H X F B E : Type} [DecidableEq I] [DecidableEq X] [DecidableEq F] [DecidableEq E]
  {g : Trace I H X F B} {r : Route g} {u : Splice r E}
  {p : Ends Nat E} {L : List E} {a : Partition u L}
  {A C : I → PredV Nat} {U T : PredV Nat} {D : I → Rel Nat} {M : B → Rel Nat}
  {s : Signal (Sum B H)} {q : F → List E} {k : Bool → List (List E)}
  {c : Frame Nat} {base : Nat} {d : Ends F E} {f : Bool → F} {W : List F}
  {b : Bool → Nat}

structure Output (p : Ends Nat E) (L : List E) (q : F → List E)
    (W : List F) (k : Bool → List (List E)) (R : Rel Nat)
    (T : PredV Nat) (base n : Nat) (out : List Arc) : Prop where
  length : out.length ≤ budget n
  labels : limited T base n out
  next : ∃ P t, plain P = R ∧ Fresh p L q W k t P ∧ Cert P (graph out) T

theorem solved (stored : Store p a U A C D) (phys : apart A U) (priv : apart C U)
    (linking : Attach p u.link U M) (keep : ∀ x, T x → U x)
    (pl : Plane p d L) (z : Chart c T p d L f W q b k)
    (exp : Expansion u q k) (h : Solution g f s) (free : ∀ x, T x → x < base) :
    ∃ out, Output p L q W k (result D M) T base (total c) out := by
  obtain ⟨P,Q,zs,good⟩ := request stored h.picks
  let l := fun i => s (.inl i)
  have physical := parts_cover l linking (support_cover (fun i => (good i).real) phys)
  have code := parts_cover l linking (support_cover (fun i => (good i).code) priv)
  have localBits := paint (fun i => (good i).paint)
  have arcs := parts_respect (h := l) linking a.active localBits.longSide
    (old_respects s (fun i => (good i).respects))
  have agreed := recover exp localBits h z.filled
  have saved := exact_parts (fun i => (good i).implements) M l
  obtain ⟨out,n,limits,cert⟩ := two_faces physical code saved keep pl z agreed arcs free
  refine ⟨out,n,limits,_,_,?_,refresh pl z agreed arcs,cert⟩
  rw [plain_gauge,assembled,show (fun i => plain (P i)) = D from funext (fun i => (good i).net)]

theorem merge (stored : Store p a U A C D) (phys : apart A U) (priv : apart C U)
    (linking : Attach p u.link U M) (keep : ∀ x, T x → U x)
    (pl : Plane p d L) (z : Chart c T p d L f W q b k)
    (exp : Expansion u q k) (exposed : ∀ j, ∃ x, g.face x = f j)
    (free : ∀ x, T x → x < base) :
    ∃ out, Output p L q W k (result D M) T base (total c) out := by
  obtain ⟨s,h⟩ := choose exposed
  exact solved stored phys priv linking keep pl z exp h free

end Reach.Ribbons
