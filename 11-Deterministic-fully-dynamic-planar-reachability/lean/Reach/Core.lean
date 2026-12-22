module
public import Std

@[expose] public section

/-! Reflexive reachability and replacement of subgraphs by terminal relations.
    The common carrier includes isolated vertices. Supports are explicit. -/
namespace Reach

abbrev Rel (V : Type) := V → V → Prop
abbrev PredV (V : Type) := V → Prop

inductive Path {V : Type} (E : Rel V) (s : V) : V → Prop
  | nil : Path E s s
  | step {u v : V} : Path E s u → E u v → Path E s v

variable {V I : Type} {E F : Rel V} {s t x y : V}

theorem Path.edge (e : E x y) : Path E x y := .step .nil e

theorem Path.trans (p : Path E s x) (q : Path E x t) : Path E s t := by
  induction q with
  | nil => exact p
  | step _ e ih => exact ih.step e

theorem Path.expand (p : Path E s t) (h : ∀ x y, E x y → Path F x y) :
    Path F s t := by
  induction p with
  | nil => exact .nil
  | step _ e ih => exact ih.trans (h _ _ e)

def join (E : I → Rel V) : Rel V := fun x y => ∃ i, E i x y
def add (E F : Rel V) : Rel V := fun x y => E x y ∨ F x y
def clip (E : Rel V) (T : PredV V) : Rel V :=
  fun x y => T x ∧ T y ∧ Path E x y

/-- `T` includes all interfaces, query ends and endpoints of external arcs.
The support predicate makes no connectivity assumption. -/
structure Cover (E : I → Rel V) (A : I → PredV V) (T : PredV V) : Prop where
  supported : ∀ i x y, E i x y → A i x ∧ A i y
  separated : ∀ i j x, A i x → A j x → i = j ∨ T x

variable {P : I → Rel V} {A : I → PredV V} {T : PredV V}

/-- Inductive invariant at the tip of a path. Either the tip is a terminal
already reached in the summary or one piece holds the final segment. -/
theorem Cover.split (c : Cover P A T) (ht : T s) (p : Path (join P) s t) :
    (T t ∧ Path (join (fun i => clip (P i) T)) s t) ∨
    ∃ i a, A i t ∧ T a ∧ Path (join (fun i => clip (P i) T)) s a ∧ Path (P i) a t := by
  induction p with
  | nil => exact Or.inl ⟨ht, .nil⟩
  | @step x y _ e ih =>
    obtain ⟨j, e⟩ := e
    obtain ⟨ax, ay⟩ := c.supported _ _ _ e
    right
    rcases ih with ⟨tx, px⟩ | ⟨i,a,ai,ta,pa,q⟩
    · exact ⟨j, x, ay, tx, px, .edge e⟩
    · rcases c.separated i j x ai ax with rfl | tx
      · exact ⟨i, a, ay, ta, pa, q.step e⟩
      · exact ⟨j, x, ay, tx, pa.step ⟨i, ta, tx, q⟩, .edge e⟩

theorem Cover.compress (c : Cover P A T) (hs : T s) (ht : T t) :
    Path (join P) s t ↔ Path (join (fun i => clip (P i) T)) s t := by
  constructor
  · intro p
    rcases c.split hs p with ⟨_, q⟩ | ⟨i, a, _, ha, q, r⟩
    · exact q
    · exact q.step ⟨i, ha, ht, r⟩
  · intro q
    apply q.expand
    rintro x y ⟨i, _, _, p⟩
    exact p.expand (fun _ _ e => .edge ⟨i,e⟩)

/-- Replace each physical piece by any gadget that implements its
terminal-to-terminal paths. Internal gadget identities must be private. -/
theorem Cover.replace {Q : I → Rel V} {B : I → PredV V}
    (c : Cover P A T) (d : Cover Q B T)
    (exactPiece : ∀ i x y, T x → T y → (Path (P i) x y ↔ Path (Q i) x y))
    (hs : T s) (ht : T t) :
    Path (join P) s t ↔ Path (join Q) s t := by
  rw [c.compress hs ht, d.compress hs ht]
  have eq : (fun i => clip (P i) T) = (fun i => clip (Q i) T) := by
    funext i x y
    apply propext
    constructor
    · rintro ⟨tx, ty, p⟩
      exact ⟨tx, ty, (exactPiece i x y tx ty).mp p⟩
    · rintro ⟨tx, ty, p⟩
      exact ⟨tx, ty, (exactPiece i x y tx ty).mpr p⟩
  rw [eq]

end Reach
