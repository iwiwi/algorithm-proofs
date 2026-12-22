module
public import Planar.Target
public import Planar.Overlay

@[expose] public section

/-! Replace each ribbon by a chain of three segments. Even loops can be kept.
    The two internal vertices belong to that ribbon alone. Only the middle
    segment takes a price. The outer two collapse under projection. -/
namespace Planar.QSplit

inductive Vertex (V R : Type) where
  | old (v : V)
  | peg (r : R) (side : Bool)
deriving DecidableEq

inductive Part (R : Type) where
  | start (r : R)
  | mid (r : R)
  | stop (r : R)
deriving DecidableEq

variable {V R E : Type}

def Part.ribbon : Part R → R
  | .start e | .mid e | .stop e => e

def Part.map (f : E → R) : Part E → Part R
  | .start e => .start (f e)
  | .mid e => .mid (f e)
  | .stop e => .stop (f e)

def chain (G : Graph V E) (f : E → R) : Graph (Vertex V R) (Part E) where
  tail
    | .start e => .old (G.tail e)
    | .mid e => .peg (f e) false
    | .stop e => .peg (f e) true
  head
    | .start e => .peg (f e) false
    | .mid e => .peg (f e) true
    | .stop e => .old (G.head e)

def price (w : E → Nat) : Part E → Nat
  | .mid e => w e
  | _ => 0

theorem price_set [DecidableEq E] (w : E → Nat) (e : E) (v : Nat) :
    price (set w e v) = set (price w) (.mid e) v := by
  funext s
  cases s <;> simp [price,set]

theorem price_step [DecidableEq E] (w : E → Nat) (xs : List (E × Nat)) :
    price (Buffer.write w xs) =
    Buffer.write (price w) (xs.map fun p => (Part.mid p.1,p.2)) := by
  induction xs generalizing w with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨e,v⟩
    simp only [List.map_cons,Buffer.write,ih,price_set]

variable {G : Graph V E} {w : E → Nat}

theorem expand (f : E → R) {s t : V} {a : Nat} (p : Walk G w s t a) :
    Walk (chain G f) (price w) (.old s) (.old t) a := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    have h := Walk.cons (G:=chain G f) (w:=price w) (.start e)
      (Walk.cons (G:=chain G f) (w:=price w) (.mid e) (Walk.cons (G:=chain G f) (w:=price w) (.stop e) ih))
    simpa only [chain,price,Nat.zero_add] using h

def project (A : Graph V R) : Vertex V R → V
  | .old v => v
  | .peg r false => A.tail r
  | .peg r true => A.head r

theorem contract (A : Graph V R) (f : E → R)
    (tail : ∀ e, A.tail (f e) = G.tail e) (head : ∀ e, A.head (f e) = G.head e)
    {s t : Vertex V R} {a : Nat} (p : Walk (chain G f) (price w) s t a) :
    Walk G w (project A s) (project A t) a := by
  induction p with
  | nil => exact .nil _
  | cons r _ ih =>
    cases r <;> simp only [chain,price,project,tail,head,Nat.zero_add] at ih ⊢
    · exact ih
    · exact .cons _ ih
    · exact ih

theorem exact (A : Graph V R) (f : E → R)
    (tail : ∀ e, A.tail (f e) = G.tail e) (head : ∀ e, A.head (f e) = G.head e)
    (s t : V) (v : Option Nat) :
    Exact (chain G f) (price w) (.old s) (.old t) v ↔ Exact G w s t v := by
  have eq (d : Nat) : Walk (chain G f) (price w) (.old s) (.old t) d ↔ Walk G w s t d :=
    ⟨contract A f tail head,expand f⟩
  cases v <;> simp only [Exact,eq]

/-- The carrier includes even the connectivity-only ribbons. -/
def carrier {n m k} (g : Target.Map n m k) : Graph (Fin n) (Fin (m+k)) where
  tail e := g.atV (e,false)
  head e := g.atV (e,true)

def subdivide {n m k} (g : Target.Map n m k) :=
  chain (Target.graph g) (Fin.castAdd k)

theorem preserves {n m k} (g : Target.Map n m k) (w : Fin m → Nat)
    (s t : Fin n) (v : Option Nat) :
    Exact (subdivide g) (price w) (.old s) (.old t) v ↔ Exact (Target.graph g) w s t v :=
  exact (carrier g) (Fin.castAdd k) (fun _ => rfl) (fun _ => rfl) s t v

theorem stream {n m k} (g : Target.Map n m k) (w : Fin m → Nat)
    (xs : List (Fin m × Nat)) (s t : Fin n) (v : Option Nat) :
    Exact (subdivide g) (Buffer.write (price w) (xs.map fun p => (Part.mid p.1,p.2)))
      (.old s) (.old t) v ↔ Exact (Target.graph g) (Buffer.write w xs) s t v := by
  rw [←price_step]
  exact preserves _ _ _ _ _

def IsSimple (G : Graph V R) :=
  (∀ r, G.tail r ≠ G.head r) ∧
  (∀ r s, G.tail r = G.tail s → G.head r = G.head s → r = s) ∧
  (∀ r s, G.tail r = G.head s → G.head r ≠ G.tail s)

theorem simple (A : Graph V R) : IsSimple (chain A id) := by
  refine ⟨fun r => ?_,fun r s => ?_,fun r s => ?_⟩
  · cases r <;> simp [chain]
  · cases r <;> cases s <;> simp [chain] <;> grind
  · cases r <;> cases s <;> simp [chain]

end Planar.QSplit
