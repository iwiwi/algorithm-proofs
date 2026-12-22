module
public import Reach.Fund

@[expose] public section

/-! A finite disjoint family of current connected components. Its
port names and support edge labels live in the controller pool. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports

structure Group (n : Nat) (V E : Type) : Type 1 where
  c : Component n
  vertex : c.V → Fin n
  port : c.ports → V
  key : c.f.Edge → E

variable {V E : Type} [DecidableEq V] {p : Ends V E} {U : List V}
  {N : V → Nat} {S : PredV E} {s z z' : Live E} {A B C : V → VertexTree V}
  {next : Live E → Operation E → Live E} {inv : Live E → Prop}
  {step : Live E → (V → VertexTree V) → Operation E → V → VertexTree V}
  {n i j k b : Nat} {D : PredV Nat} {bank old : Cache} {scope : Signal Nat}
  {c : Component n} {ι : c.ports → V} {η : c.f.Edge → E}
variable {g h : Group n V E} {G H : List (Group n V E)}
    {o a u : Cache} {pay time work : Nat}

noncomputable def zone : List (Group n V E) → Signal Nat
  | [] => fun _ => false
  | g::G => fun x => g.c.dom x || zone G x

def clean : List (Group n V E) → Prop
  | [] => True
  | g::G => leavesApart g.c.dom (zone G) ∧ clean G

structure Fits (p : Ends V E) (N : V → Nat) (s : Live E) (g : Group n V E) : Prop where
  image : Piece p s g.c.support g.port g.key
  name : ∀ v, N (g.port v) = 4*g.c.a v

structure Draw (p : Ends V E) (N : V → Nat) (s : Live E) (G : List (Group n V E)) : Prop where
  disjoint : clean G
  atGroup : ∀ g, g ∈ G → Fits p N s g
  active : ∀ e, s.live e → ∃ g, g ∈ G ∧ ∃ x, g.key x = e

def changesAt (c d : Component n) (D : PredV Nat) :=
  ∃ t, Naming.Edit c.f.ends d.f.ends c.f.rot d.f.rot
    (c.f.dir c.M) (d.f.dir d.M) c.a d.a D t
def changesTo (G H : List (Group n V E)) (D : PredV Nat) :=
  ∀ g, g ∈ G → ∀ h, h ∈ H → changesAt g.c h.c D

omit [DecidableEq V] in
theorem named_port (d : Fits p N s g) (x) : g.c.dom (N (g.port x)) = true := by
  rw [d.name]
  exact tag_on.mpr ⟨_,rfl,rfl⟩

omit [DecidableEq V] in
theorem all_ports (m : g ∈ G) : Tape.inside g.c.dom (zone G) := by
  induction G with
  | nil => contradiction
  | cons h H ih =>
    intro x l
    apply Bool.or_eq_true_iff.mpr
    rcases List.mem_cons.mp m with rfl|a
    · exact .inl l
    exact .inr (ih a x l)

omit [DecidableEq V] in
theorem separate (d : clean G) (m : g ∈ G) (t : h ∈ G) (no : g ≠ h) :
    leavesApart g.c.dom h.c.dom := by
  induction G with
  | nil => contradiction
  | cons a G ih =>
    intro v l r
    rcases List.mem_cons.mp m with rfl|q <;> rcases List.mem_cons.mp t with eq|z
    · exact no eq.symm
    · exact d.1 _ l (all_ports z _ r)
    · subst h; exact d.1 _ r (all_ports q _ l)
    exact ih d.2 q z _ l r

omit [DecidableEq V] in
theorem same_group (d : Draw p N s G) (m : g ∈ G) (t : h ∈ G) {v w}
    (eq : g.port v = h.port w) : g = h := by
  apply Classical.byContradiction
  intro ne
  have u := named_port (d.atGroup _ m) v
  rw [eq] at u
  exact separate d.disjoint m t ne _ u (named_port (d.atGroup _ t) w)

end Reach.Pairs
