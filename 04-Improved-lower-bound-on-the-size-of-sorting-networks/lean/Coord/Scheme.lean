module

public import Coord.Fault

/-! # The symbolic pass and its local requirements -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

open Supply

inductive Tag (R : Nat) where
  | A | W
  | one (k : Stamp) (i : Fin R)
  | C (i j : Fin R)
  | K (i j b d : Fin R)

abbrev Code (R : Nat) := Port (Tag R)

/-- A face records only the occupied ports and their extreme paths. -/
inductive Face where
  | null | free | pair (high : Bool) | done | due (low : Bool)
  deriving DecidableEq, Repr

variable {R S : Nat} {α : Type}

def Port.face : Port α → Face
  | .null => .null
  | .free => .free
  | .pair h => .pair h
  | .done => .done
  | .due h _ => .due h

def Cell.face : Cell S → Face
  | .null => .null
  | .free => .free
  | .pair h => .pair h
  | .done _ => .done
  | .due h _ => .due h

def Face.flip (o : Bool) : Face → Face
  | .pair h => .pair (sign o h)
  | .due h => .due (sign o h)
  | .free => .free
  | .null => .null
  | .done => .done

@[simp] theorem Port.flip_face (o : Bool) (a : Port α) :
    (a.flip o).face = a.face.flip o := by cases a <;> rfl

@[simp] theorem Cell.reflect_face (o : Bool) (a : Cell S) :
    (a.reflect o).face = a.face.flip o := by cases a <;> rfl

theorem gives.face {c : Scope S} {o : Bool} {a : Task S} {q : Request S} {A : Cell S}
    (h : gives c o a q A) : A.face = a.face := by cases h <;> rfl

def base (f : Paint R) (i : Fin R) : Fin (10*R) := coord 0 (f i)

def Tag.color (f : Paint R) : Tag R → Job (10*R)
  | .A => .A
  | .W => .W
  | .one k i => .one k (base f i)
  | .C i j => if f i=f j then .C (base f i) else .marked false
  | .K i j u v => if f i=f j ∧ f u=f v then .K else .marked true

def color (f : Paint R) : Code R → Task (10*R)
  | .null => .null
  | .free => .free
  | .pair h => .pair h
  | .done => .done
  | .due h j => .due h (j.color f)

theorem color_face (f : Paint R) (a : Code R) : (color f a).face = a.face := by cases a <;> rfl

theorem color_flip (f : Paint R) (a : Code R) (o : Bool) :
    color f (a.flip o) = (color f a).flip o := by cases a <;> rfl

theorem Tag.fair (f : Paint R) (j : Tag R) (k : Nat) :
    (j.color f).Fair (scope R k) := by
  cases j with
  | one _ i => exact Supply.fair (f i) k
  | C i j => simp only [color]; split; exact Supply.fair (f i) k; trivial
  | K => simp only [color]; split <;> trivial
  | _ => trivial

def Tag.fuel : Tag R → Nat
  | .A | .one _ _ => 6
  | .W | .C _ _ => 3
  | .K _ _ _ _ => 1

def fuel : Code R → Nat
  | .free => 16
  | .pair _ => 24
  | .due _ j => j.fuel
  | _ => 0

def Tag.stub (i : Fin R) : Tag R → Nat
  | .one _ j => if i=j then 1 else 0
  | _ => 0

def stub (i : Fin R) : Code R → Nat
  | .due _ j => j.stub i
  | _ => 0

theorem fuel_flip (o : Bool) (a : Code R) : fuel (a.flip o) = fuel a := by cases a <;> rfl
theorem stub_flip (o : Bool) (a : Code R) (i : Fin R) : stub i (a.flip o) = stub i a := by cases a <;> rfl

def incident (i : Fin R) : Link R → Nat
  | .none => 0
  | .some (a,b) => (if i=a then 1 else 0) + (if i=b then 1 else 0)

theorem incidence (i : Fin R) (e : Edges R) (z : Link R) :
    (Pieces.ends (add e z)).count i = (Pieces.ends e).count i + incident i z := by
  cases z with
  | none => simp [add,incident]
  | some p =>
    obtain ⟨x,y⟩ := p
    simp only [add,incident,Pieces.ends,List.count_cons,beq_iff_eq]
    grind

namespace Face

/-- false denotes the all-maxima path, true the all-minima path. -/
def path (o : Bool) : Face → Prop
  | .free => True
  | .pair h => o = !h
  | .due h => o = h
  | _ => False

abbrev middle (a b l u : Face) : Prop :=
  (l = .pair false ∧ u = .null ∧ a = .free ∧ b = .free) ∨
  ((l = .done ∨ (l = .due true ∧ (a.path true ∨ b.path true))) ∧
   (u = .done ∨ (u = .due false ∧ (a.path false ∨ b.path false))))

def side (a d : Face) : Prop :=
  match a with
  | .pair h => d = .done ∨ d = .due h
  | _ => d = .null

structure Fits (a b l u d g : Face) : Prop where
  main : middle a b l u
  first : side a d
  second : side b g

theorem Fits.swap {a b l u d g : Face} (h : Fits a b l u d g) : Fits b a l u g d := by
  refine ⟨?_,h.second,h.first⟩
  have := h.main; unfold middle at *; grind

end Face

structure Schema (v : Fin R) (a b l u d g : Code R) (z : Link R) : Prop where
  fits : Face.Fits a.face b.face l.face u.face d.face g.face
  drop : fuel l+fuel u+fuel d+fuel g+1 ≤ fuel a+fuel b
  degree : ∀ i, incident i z + stub i l + stub i u + stub i d + stub i g ≤
    stub i a + stub i b + (if i=v then 2 else 0)
  move : ∀ f : Paint R, ∀ o, Move (scope R v.val) o
    (mint (store v) (base f v) (gap f z))
    (color f a) (color f b) (color f l) (color f u) (color f d) (color f g)

def Script (v : Fin R) (a b : Code R) := ∃ l u d g z, Schema v a b l u d g z

theorem Script.swap {v : Fin R} {a b : Code R} (h : Script v a b) : Script v b a := by
  obtain ⟨l,u,d,g,z,h⟩ := h
  refine ⟨l,u,g,d,z,h.fits.swap,?_,?_,fun f o => Move.exchange (h.move f o)⟩
  · have := h.drop; omega
  · intro i; have := h.degree i; omega

end Coordinated
