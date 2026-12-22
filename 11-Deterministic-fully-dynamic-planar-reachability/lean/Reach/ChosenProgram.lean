module
public import Reach.ChosenVertical

@[expose] public section

/-! Actual selection algorithm on a numbered dual component. The two returned tables suffice to test any primal tree edge or common reserve edge. -/
namespace Reach.Cotree
open Flux Portal Alg Word
variable {V P E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r x y z : V} {e b : E} {U : List P} {W : List V} {v : V → Nat} {u : E → Nat}
  {i j k m n R : Nat}
variable {f prev : V → V} {tag : V → E} {T : Options} {A : DF.State} {D : Tree Nat}
  {G : Items} {l : V → Nat}

abbrev Pick := Options × Options

def takeTree (t : Pick) (a : Item) := !(marked t.1 a || marked t.2 a)
def takeReserve (t : Pick) (a : Item) := marked t.1 a

def plan (D : Tree Nat) (G H : Items) (w : List Nat) : Pick :=
  let A := horiz H w
  (options H (parent A),options G (prior D A))

def run (G : Items) (w : List Nat) (x R : Nat) :=
  let D := Image.dist G x
  let i := Remainder.pick D R w
  plan D G (band D R i G) w

def realizes (d : Ends V E) (L F : List E) (v : V → Nat) (u : E → Nat) (s : Decrement.State V E)
    (t : Pick) :=
  ∀ x y e, e ∈ L → joins d e x y →
    (takeTree t (v x,v y,u e) = true ↔ Decrement.tree L s e) ∧
    (takeReserve t (v x,v y,u e) = true ↔ e ∈ F)

def initial (f prev : V → V) (r : V) (tag label : V → E) : Decrement.State V E :=
  ⟨fun _ => False,assigned (outside f) tag,f,fun x => f x=x,up f prev r,fun t => label t.2⟩

theorem reads {B : Options} {par : V → V} {label : V → E} {h k : Rel Nat}
    (a : Selections d F v u h (outside f) T par tag)
    (b : Selections d L v u k (over f r) B prev label) (w : Universe W) :
    realizes d L (reserve W f tag) v u (initial f prev r tag label) (T,B) := by
  intro x y e m g
  have l := a.hit g
  have t := b.hit g
  simp only [takeTree,takeReserve,reserve_iff w,Decrement.tree,initial,Decrement.blocked,
    Decrement.chosen,Free.unite,up_iff,Bool.not_eq_true',Bool.eq_false_iff,l]
  grind

theorem construct [DecidableEq P] [DecidableEq V] [DecidableEq E] [Inhabited E]
    (s : Sphere p d L U W) (c : Image d L v u G) (cub : Cubic p L) (r : V) (pos : 0 < R) :
    ∃ F l st, Decrement.Valid d L F r l R st ∧ (∀ b, ¬st.X b) ∧ R*F.length ≤ W.length ∧
      realizes d L F v u st (run G (W.map v) (v r) R) := by
  let D := Image.dist G (v r)
  let l := Distance.level D ∘ v
  let i := Remainder.pick D R (W.map v)
  let H := band D R i G
  let A := horiz H (W.map v)
  have g := c.at_band D R i
  have w := s.faces
  have a := (g.legal w).first
  have lev := c.levels s.dualConnected r
  obtain ⟨f,m⟩ := g.rooted w
  obtain ⟨par,tag,h⟩ := choose g (m.want g a)
  obtain ⟨prev,label,k⟩ := choose c (m.ascend g a lev)
  have z := of_choices g a m h
  have t := of_prior k
  obtain ⟨j,b⟩ := Image.cheap D v W pos
  obtain ⟨eq,walk,link⟩ := setup z.reps
  have q : Setup (whole d L) l f R :=
    from_buckets (s.input cub) (symmetric d L) lev j z.reps.fix eq walk link
  refine ⟨reserve W f tag,l,initial f prev r tag label,⟨z.good w,t.ready q lev,t.names⟩,
    fun _ p => p,Nat.le_trans (Nat.mul_le_mul_left _ (z.price w)) b,reads h k w⟩

end Reach.Cotree
