module
public import Reach.DepthTour

@[expose] public section

/-! The combinatorial specification of a numbered tree tour uses only non-loop adjacencies and simple inequalities. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

abbrev Rank := Nat → Nat → Nat

def position (k : Rank) (a : Branch A E) := k (src a) (dst a)
def tip (k : Rank) (e : Back A E) := k (tail e) (head e)
def plug (k : Rank) (e : Back A E) := k (head e) (tail e)
def armIn (r : Nat) (a : Branch A E) := anc A r (src a)
def inRoot (r : Nat) (e : Back A E) := anc A r (tail e)

def between (i j x : Nat) := i < x ∧ x ≤ j ∨ j < x ∧ x ≤ i
def apart (k : Rank) (e f : Back A E) :=
  between (tip k e) (plug k e) (tip k f) ↔ between (tip k e) (plug k e) (plug k f)

def Clears (A : State) (E : Wave.Arcs) (r : Nat) (k : Rank) :=
  ∀ ⦃e f : Back A E⦄, inRoot r e → inRoot r f → e ≠ f → apart k e f

structure Contour (A : State) (E : Wave.Arcs) (r : Nat) (k : Rank) : Prop where
  exactAt : ∀ ⦃x y u v⦄, localG A E r x y → localG A E r u v → k x y = k u v → x=u ∧ y=v
  segment : ∀ ⦃x y u v⦄, child A x y → anc A r x → localG A E r u v →
    (anc A y u ↔ k x y < k u v ∧ k u v ≤ k y x)

variable {m : Canvas A E r} {w : m.X → Nat} {q : Rank}

theorem Canvas.Opened.contour (o : m.Opened w) (g : View A E) (h : Root A r) :
    Contour A E r (m.label w) := by
  constructor
  · intro x y u v a b p
    obtain ⟨i,rfl,rfl⟩ := m.dart a
    obtain ⟨j,rfl,rfl⟩ := m.dart b
    change m.label w _ (m.toV i) = m.label w _ (m.toV j) at p
    rw [m.at_label,m.at_label] at p
    have := o.rank.inj p
    subst j; exact ⟨rfl,rfl⟩
  intro x y u v a b p
  obtain ⟨i,rfl,rfl⟩ := m.dart (g.wood_sub ⟨b,g.trans b (g.parent_edge a).1,.inl a⟩)
  obtain ⟨j,rfl,rfl⟩ := m.dart p
  have d := o.interval g h (i:=i) a j
  rw [←m.at_label w i,←m.at_label w j,←m.at_label w (m.s.t i),m.opposite] at d
  exact d

namespace View
variable (g : View A E)
include g

theorem back_local (h : Root A r) (p : inRoot r e) :
    localG A E r (tail e) (head e) :=
  ⟨p,g.lower_root h p (g.returns e),e.property.1,fun v =>
    Nat.ne_of_lt e.property.2.1 (congrArg (pre A) v.symm)⟩

omit g in
theorem arm_ne (_g : View A E) (a : Branch A E) : src a ≠ dst a := by
  rcases a.property with k|k
  · exact k.2.2
  exact fun v => Nat.ne_of_lt k.2.1 (congrArg (pre A) v.symm)

theorem arm_local (h : Root A r) (p : armIn r a) :
    localG A E r (src a) (dst a) :=
  ⟨p,g.closed h p (g.arm a),g.arm a,g.arm_ne _⟩

theorem back_free (e : Back A E) : ¬forestG A (tail e) (head e) :=
  fun k => k.elim (g.no_up _) (fun u => e.property.2.2 u.2.1)

theorem turn_back (v : plain E x y) (p : ¬forestG A x y) (l : pre A y ≤ pre A x) :
    back A E x y :=
  ⟨v.1,Nat.lt_of_le_of_ne l (fun e => v.2 (g.distinct (g.source v.1)
    (g.source (g.symm v.1)) e.symm)),fun h => p (.inr ⟨g.source v.1,h,Ne.symm v.2⟩)⟩

end View

end Reach.DF
