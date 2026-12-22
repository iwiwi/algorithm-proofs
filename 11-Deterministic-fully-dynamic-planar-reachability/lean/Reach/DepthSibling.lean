module
public import Reach.DepthEuler

@[expose] public section

/-! How a choice of rotation orders the leaf occurrences below different sibling branches. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

structure Tour (A : State) (E : Wave.Arcs) (r : Nat) (k : Rank) : Prop extends Contour A E r k where
  g : View A E
  root : Root A r

def direction (k : Rank) (e : Back A E) := decide (plug k e < tip k e)

variable {k : Rank} {sides : Back A E → Bool}
namespace Tour
variable (t : Tour A E r k)
include t

theorem edge (q : inRoot r e) : localG A E r (tail e) (head e) := t.g.back_local t.root q

theorem inv (q : inRoot r e) : localG A E r (head e) (tail e) := t.g.symmetric.on _ (t.edge q)

theorem atArm (q : armIn r a) : localG A E r (src a) (dst a) := t.g.arm_local t.root q

theorem tip_ne (h : inRoot r e) : tip k e ≠ plug k e :=
  fun v => (t.edge h).2.2.2 (t.exactAt (t.edge h) (t.inv h) v).1

theorem tip_inj (p : inRoot r e) (q : inRoot r f) (h : tip k e = tip k f) : e=f :=
  back_eq (t.exactAt (t.edge p) (t.edge q) h).1 (t.exactAt (t.edge p) (t.edge q) h).2

theorem arm_inj (p : armIn r a) (q : armIn r b) (h : position k a = position k b) :
    a=b := edge_eq (t.exactAt (t.atArm p) (t.atArm q) h).1 (t.exactAt (t.atArm p) (t.atArm q) h).2

theorem under (h : armIn r a) (q : below a e) : inRoot r e :=
  t.g.trans h (t.g.ancestor q)

theorem owner (h : inRoot r e) (q : below a e) : armIn r a :=
  t.g.lower_root t.root h (t.g.ancestor q)

theorem position_le (h : inRoot r e) (q : below a e) : position k a ≤ tip k e := by
  rcases q with ⟨p,v⟩|rfl
  · exact Nat.le_of_lt (((t.segment p (t.owner h (.inl ⟨p,v⟩)) (t.edge h)).mp v).1)
  exact Nat.le_refl _

theorem earlier (p : inRoot r e) (q : inRoot r f) (m : below a e) (n : below b f)
    (v : src a = src b) (h : position k a < position k b) : tip k e < tip k f := by
  apply Nat.lt_of_lt_of_le _ (t.position_le q n)
  rcases m with ⟨w,d⟩|rfl
  · have u := t.owner p (a:=a) (.inl ⟨w,d⟩)
    have g : ¬anc A (dst a) (src b) := by
      rw [←v]
      exact fun h => w.2.2 (t.g.antisymm (t.g.parent_edge w).1 h)
    have f := mt (t.segment w u (t.atArm (t.owner q n))).mpr g
    have z := ((t.segment w u (t.edge p)).mp d).2
    unfold position tip at *; omega
  exact h

theorem sibling_order (p : inRoot r e) (q : inRoot r f) (m : below a e) (n : below b f)
    (v : src a = src b) (w : a≠b) (h : tip k e < tip k f) : position k a < position k b := by
  have u : position k a ≠ position k b := mt (t.arm_inj (t.owner p m) (t.owner q n)) w
  exact Nat.lt_of_not_ge fun a =>
    Nat.lt_asymm h (t.earlier q p n m v.symm (Nat.lt_of_le_of_ne a (Ne.symm u)))

end Tour

end Reach.DF
