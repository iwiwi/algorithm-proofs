module
public import Planar.QScale

@[expose] public section

namespace Planar.QPiece
open Planar.QCircuit Planar.QCircuit.Layout
open scoped Classical

variable {p q : Piece} {pad cap fee : Nat} {w : p.D → Nat}

def Chart.code (a : Chart p q) (c : p.A.Code pad cap) : q.A.Code pad cap :=
  ⟨c.signal ∘ a.d,c.pos,fun d => c.bounded (a.d d),a.generic c.clean⟩

theorem Chart.low (a : Chart p q) (c : p.A.Code pad cap) (d : q.D) :
    (a.code c).low d = c.low (a.d d) := rfl

namespace Division
variable (C : Division p) (c : p.A.Code pad cap)

noncomputable def price (fee : Nat) (w : p.D → Nat) (i : C.I) :=
  ((C.atChild i).code c).weight (C.localPrice fee w i)

theorem priced (fee : Nat) (w : p.D → Nat) (i : C.I) :
    (C.child i).A.Canonical (C.price c fee w i) :=
  ((C.atChild i).code c).canonical _

theorem lower (small : Bounded p fee w) (i : C.I) (e : C.D i) :
    c.weight w ((C.atChild i).d e) ≤ C.price c fee w i e :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (C.always small _ _)) _

theorem upper (fee : Nat) (w : p.D → Nat) (i : C.I) (e : C.D i) :
    C.price c fee w i e ≤ C.localPrice (fee*Code.scale pad cap+2*pad) (c.weight w) i e := by
  simp only [price,Code.weight,Chart.low,localPrice]
  split
  · exact Nat.le_refl _
  · exact Nat.add_le_add_left (Nat.le_of_lt (c.low_range _).2) _

theorem lift (small : Bounded p fee w) (i : C.I) {x y : C.V i} {m : Nat}
    (path : Walk (C.child i).graph (C.price c fee w i) x y m) :
    ∃ n ≤ m, Walk p.graph (c.weight w) ((C.atChild i).v x) ((C.atChild i).v y) n := by
  induction path with
  | nil => exact ⟨0,Nat.le_refl _,.nil _⟩
  | cons e _ ih =>
    obtain ⟨z,u,m⟩ := ih
    rw [(C.atChild _).head] at m
    rw [(C.atChild _).tail]
    exact ⟨_,Nat.add_le_add (C.lower c small i e) u,.cons _ m⟩

def Encoded (S : p.V → Prop) (fee : Nat) (w : p.D → Nat) (T : C.Arc S → Nat) :=
  ∀ e, Exact (C.child e.i).graph (C.price c fee w e.i) e.x e.y (some (T e))

noncomputable def encodedTable (S : p.V → Prop) (fee : Nat) (w : p.D → Nat) (e : C.Arc S) :=
  (C.child e.i).distance (C.price c fee w e.i) e.x e.y

theorem encoded (S : p.V → Prop) (fee : Nat) (w : p.D → Nat) :
    C.Encoded c S fee w (C.encodedTable c S fee w) := fun _ => Piece.correct _ _ _ _

variable {C c} {S : p.V → Prop} {T : C.Arc S → Nat} {x y : p.V} {n : Nat}

theorem Encoded.project (b : C.Encoded c S fee w T) (small : Bounded p fee w)
    (path : Walk (C.union S) T x y n) :
    ∃ m ≤ n, Walk p.graph (c.weight w) x y m := by
  induction path with
  | nil => exact ⟨_,Nat.le_refl _,.nil _⟩
  | cons e _ ih =>
    obtain ⟨_,l,u⟩ := C.lift c small _ (b e).1
    obtain ⟨_,r,v⟩ := ih
    exact ⟨_,Nat.add_le_add l r,u.append v⟩

theorem Encoded.route (b : C.Encoded c S fee w T) (s : C.visible S x) (t : C.visible S y)
    (path : Walk p.graph (c.weight w) x y n) :
    ∃ m ≤ n, Walk (C.union S) T x y m := by
  let high := fee*Code.scale pad cap+2*pad
  have z := C.ideal_ok S high (c.weight w)
  obtain ⟨_,l,u⟩ := z.compress s t path
  have small (e : C.Arc S) : T e ≤ C.ideal S high (c.weight w) e := by
    obtain ⟨_,k,h⟩ := (z e).1.mono (C.upper c fee w e.i)
    exact Nat.le_trans ((b e).2 _ h) k
  obtain ⟨_,v,h⟩ := u.mono small
  exact ⟨_,Nat.le_trans v l,h⟩

theorem Encoded.correct (b : C.Encoded c S fee w T) (small : Bounded p fee w)
    (s : C.visible S x) (t : C.visible S y) :
    Exact (C.union S) T x y (some (p.distance (c.weight w) x y)) := by
  have h := p.correct (c.weight w) x y
  have lower : ∀ d, Walk (C.union S) T x y d → p.distance (c.weight w) x y ≤ d := by
    intro d path
    obtain ⟨_,v,e⟩ := b.project small path
    exact Nat.le_trans (h.2 _ e) v
  obtain ⟨_,u,v⟩ := b.route s t h.1
  exact ⟨Nat.le_antisymm u (lower _ v) ▸ v,lower⟩

theorem Encoded.decode (b : C.Encoded c S fee w T) (small : Bounded p fee w)
    (s : C.visible S x) (t : C.visible S y) (fit : p.n ≤ cap)
    (path : Exact (C.union S) T x y (some n)) :
    Exact p.graph w x y (some (n/Code.scale pad cap)) := by
  have h := Option.some.inj (exact_unique path (b.correct small s t))
  rw [h,c.correct p.G fit (p.correct w x y) (p.correct (c.weight w) x y)]
  exact p.correct _ _ _

end Division
end Planar.QPiece
