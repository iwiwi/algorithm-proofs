module
public import Planar.QTariff

@[expose] public section

/-! Exact distance tables restricted to exposed vertices. This
    formulation allows a shared edge to have a different price in
    its non-owning child. -/
namespace Planar.QPiece
open scoped Classical

variable {p : Piece} {fee : Nat} {w : p.D → Nat}

noncomputable def Piece.distance (p : Piece) (w : p.D → Nat) (x y : p.V) :=
  (Piece.finite w x y).choose

theorem Piece.correct (p : Piece) (w : p.D → Nat) (x y : p.V) :
    Exact p.graph w x y (some (p.distance w x y)) := (Piece.finite w x y).choose_spec

namespace Division
variable (C : Division p)

def showAt (S : p.V → Prop) (i) (x : C.V i) :=
  (C.child i).active x ∨ S ((C.atChild i).v x)

def visible (S : p.V → Prop) (x : p.V) :=
  S x ∨ ∃ i y, (C.atChild i).v y = x ∧ (C.child i).active y

theorem all_visible (S : p.V → Prop) (i) (x : C.V i) :
    C.visible S ((C.atChild i).v x) ↔ C.showAt S i x := by
  constructor
  · rintro (e|⟨j,y,eq,g⟩)
    · exact .inr e
    left
    by_cases m : i = j
    · subst j
      rwa [←(C.atChild i).unique y x eq]
    · exact C.meet m x y eq.symm
  · rintro (v|s)
    · exact .inr ⟨i,x,rfl,v⟩
    · exact .inl s

theorem inherited (S : p.V → Prop) {x} (v : p.active x) : C.visible S x := by
  obtain ⟨i,y,rfl⟩ := C.at_vertex x
  exact .inr ⟨_,y,rfl,(C.atChild i).inheritMark y v⟩

structure Arc (C : Division p) (S : p.V → Prop) where
  i : C.I
  x : C.V i
  y : C.V i
  a : C.showAt S i x
  b : C.showAt S i y

def union (S : p.V → Prop) : Graph p.V (C.Arc S) where
  tail u := (C.atChild u.i).v u.x
  head u := (C.atChild u.i).v u.y

def Prices (S : p.V → Prop) (fee : Nat) (w : p.D → Nat) (T : C.Arc S → Nat) :=
  ∀ e, Exact (C.child e.i).graph (C.localPrice fee w e.i) e.x e.y (some (T e))

noncomputable def ideal (S : p.V → Prop) (fee : Nat) (w : p.D → Nat) (e : C.Arc S) :=
  (C.child e.i).distance (C.localPrice fee w e.i) e.x e.y

theorem ideal_ok (S : p.V → Prop) (fee : Nat) (w : p.D → Nat) :
    C.Prices S fee w (C.ideal S fee w) := fun _ => Piece.correct _ _ _ _

variable {C : Division p} {S : p.V → Prop} {T : C.Arc S → Nat} {x y : p.V} {n : Nat}

theorem Prices.expand (c : C.Prices S fee w T) (small : Bounded p fee w)
    (path : Walk (C.union S) T x y n) : ∃ m ≤ n, Walk p.graph w x y m := by
  induction path with
  | nil => exact ⟨_,Nat.le_refl _,.nil _⟩
  | cons e _ ih =>
    obtain ⟨a,l,g⟩ := C.project small _ (c e).1
    obtain ⟨b,r,h⟩ := ih
    exact ⟨_,Nat.add_le_add l r,g.append h⟩

theorem Prices.segment (c : C.Prices S fee w T)
    (i) {a b : C.V i} (u : C.showAt S i a) (v : C.showAt S i b)
    (q : Walk (C.child i).graph (C.localPrice fee w i) a b n) :
    ∃ m ≤ n, Walk (C.union S) T ((C.atChild i).v a) ((C.atChild i).v b) m := by
  let e : C.Arc S := ⟨i,a,b,u,v⟩
  have f := Walk.cons (G:=C.union S) (w:=T) e (.nil _)
  exact ⟨T e,(c e).2 _ q,f⟩

theorem real_step (C : Division p) (fee) (w : p.D → Nat) (e : p.D) :
    Walk (C.child (C.host e)).graph (C.localPrice fee w (C.host e))
      ((C.child (C.host e)).graph.tail (C.localDart e))
      ((C.child (C.host e)).graph.head (C.localDart e)) (w e) := by
  have t := Walk.cons (G:=(C.child (C.host e)).graph)
    (w:=C.localPrice fee w (C.host e)) (C.localDart e) (.nil _)
  rwa [Nat.add_zero,C.owner_price] at t

theorem Prices.pending (c : C.Prices S fee w T) (path : Walk p.graph w x y n)
    (endSeen : C.visible S y) (i) {a b : C.V i} {k : Nat} (start : C.showAt S i a)
    (ready : (C.atChild i).v b = x)
    (q : Walk (C.child i).graph (C.localPrice fee w i) a b k) :
    ∃ m ≤ k+n, Walk (C.union S) T ((C.atChild i).v a) y m := by
  induction path generalizing i k with
  | nil s =>
    subst s
    exact c.segment i start ((C.all_visible _ _ _).mp endSeen) q
  | @cons t n d h ih =>
    let j := C.host d
    let r := C.localDart d
    have first := C.real_step fee w d
    have eq : (C.atChild i).v b = (C.atChild j).v ((C.child j).graph.tail r) :=
      ready.trans (C.owner_tail d).symm
    by_cases same : i = j
    · subst i
      have e := (C.atChild _).unique _ _ eq
      rw [e] at q
      have next := ih endSeen j start (C.owner_head d) (q.append first)
      rwa [Nat.add_assoc] at next
    · have u : (C.child i).active b := C.meet same _ _ eq
      have v := C.meet (Ne.symm same) _ _ eq.symm
      obtain ⟨z,l,p⟩ := c.segment i start (.inl u) q
      obtain ⟨b',r',q'⟩ := ih endSeen j (.inl v) (C.owner_head d) first
      rw [eq] at p
      exact ⟨_,Nat.add_le_add l r',p.append q'⟩

theorem Prices.compress (c : C.Prices S fee w T) (a : C.visible S x)
    (b : C.visible S y) (q : Walk p.graph w x y n) :
    ∃ m ≤ n, Walk (C.union S) T x y m := by
  obtain ⟨i,v,rfl⟩ := C.at_vertex x
  simpa only [Nat.zero_add] using
    c.pending q b i ((C.all_visible _ i v).mp a) rfl (.nil _)

theorem Prices.exact (c : C.Prices S fee w T) (small : Bounded p fee w)
    (a : C.visible S x) (b : C.visible S y) (d : Option Nat) :
    Exact (C.union S) T x y d ↔ Exact p.graph w x y d := by
  cases d with
  | none =>
    constructor
    · intro no n hit
      obtain ⟨m,_,p⟩ := c.compress a b hit
      exact no m p
    · intro no n hit
      obtain ⟨m,_,p⟩ := c.expand small hit
      exact no m p
  | some d =>
    constructor
    · rintro ⟨q,lo⟩
      obtain ⟨m,u,pth⟩ := c.expand small q
      have optimal : ∀ n, Walk p.graph w x y n → d ≤ n := by
        intro n h
        obtain ⟨z,r,q⟩ := c.compress a b h
        exact Nat.le_trans (lo _ q) r
      exact ⟨Nat.le_antisymm u (optimal _ pth) ▸ pth,optimal⟩
    · rintro ⟨q,lo⟩
      obtain ⟨m,u,pth⟩ := c.compress a b q
      have optimal : ∀ n, Walk (C.union S) T x y n → d ≤ n := by
        intro n h
        obtain ⟨z,r,q⟩ := c.expand small h
        exact Nat.le_trans (lo _ q) r
      exact ⟨Nat.le_antisymm u (optimal _ pth) ▸ pth,optimal⟩

end Division
end Planar.QPiece
