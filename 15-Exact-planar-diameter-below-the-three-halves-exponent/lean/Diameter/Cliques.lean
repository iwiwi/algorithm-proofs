module

public import Diameter.PlanarBatch
public import Diameter.FirstExit

@[expose] public section

/-!
# Terminal cliques and zero components

The input graph in this file is already reversed for a backward search.
A shared vertex can occur in many pieces. At a nonterminal, successive
arcs must belong to a common piece. Each numbered vertex of the
compressed network may identify multiple mutually zero-distance ports.
-/

namespace Diameter

variable {V I : Type} {G : Graph V} {H : I → Graph V} {δ : V → V → Int}
  {n : Nat} {x y : V} {a : Int}

structure Division (G : Graph V) (H : I → Graph V) where
  port : V → Prop
  sub : ∀ j u v c, H j u v c → G u v c
  cover : ∀ u v c, G u v c → ∃ j, H j u v c
  same : ∀ i j u v w a b, H i u v a → H j v w b → ¬port v → i = j

namespace Division

variable (z : Division G H)

def edge (x y : V) (w : Int) :=
  z.port x ∧ z.port y ∧ ∃ i, Shortest (H i) x y w

def seed (s x : V) (w : Int) :=
  z.port x ∧ ((z.port s ∧ x = s ∧ w = 0) ∨
    (¬z.port s ∧ ∃ i, Shortest (H i) s x w))

theorem edge_walk (h : z.edge x y a) : Walk G x y a := by
  obtain ⟨_,_,i,p⟩ := h
  exact p.1.lift (z.sub i)

theorem seed_walk (h : z.seed x y a) : Walk G x y a := by
  rcases h with ⟨_,⟨_,rfl,rfl⟩|⟨_,i,p⟩⟩
  · exact .nil _
  exact p.1.lift (z.sub i)

end Division

structure Quotient (z : Division G H) (n : Nat) where
  label : V → Nat
  rep : Nat → V
  range : ∀ v, z.port v → label v < n
  image : ∀ i, i < n → z.port (rep i) ∧ label (rep i) = i
  zero : ∀ u v, z.port u → z.port v → label u = label v → Walk G u v 0
  ordered : ∀ u v, z.edge u v 0 → label u ≤ label v

namespace Quotient

variable {z : Division G H} (q : Quotient z n) (s : V)

def net : Graph Nat := fun u v w =>
  (∃ y a, u = n ∧ z.seed s y a ∧ v = q.label y ∧ w = a+1) ∨
  ∃ x y, z.edge x y w ∧ u = q.label x ∧ v = q.label y

def price (δ : V → V → Int) (i : Nat) := if i = n then 0 else 1+δ s (q.rep i)

theorem priced (dist : Realizes G δ) (m : z.port x) :
    q.price s δ (q.label x) = 1+δ s x := by
  have lo := q.range x m
  obtain ⟨p,e⟩ := q.image _ lo
  have u := (dist s x).2 _ ((dist _ _).1.append (q.zero _ _ p m e))
  have v := (dist s _).2 _ ((dist s x).1.append (q.zero _ _ m p e.symm))
  rw [price,ite_eq_right (Nat.ne_of_lt lo)]
  omega

theorem feasible (dist : Realizes G δ) {u v w} (e : q.net s u v w) :
    q.price s δ v ≤ q.price s δ u+w := by
  rcases e with ⟨y,a,rfl,h,rfl,rfl⟩|⟨x,y,h,rfl,rfl⟩
  · have := (dist s y).2 _ (z.seed_walk h)
    rw [q.priced _ dist h.1,price,ite_eq_left rfl]
    omega
  · have := (dist s y).2 _ ((dist s x).1.append (z.edge_walk h))
    rw [q.priced _ dist h.1,q.priced _ dist h.2.1]
    omega

theorem lower (dist : Realizes G δ) {i w} (p : Walk (q.net s) n i w) :
    q.price s δ i ≤ w :=
  p.snoc_induction (fun v a => q.price s δ v ≤ a)
    (by simp [price]) (fun _ _ _ _ h e => Int.le_trans (q.feasible s dist e)
      (Int.add_le_add_right h _))

theorem arc_conditions (pos : ∀ u v w, G u v w → 0 ≤ w)
    {u v w} (e : q.net s u v w) :
    u ≤ n ∧ v ≤ n ∧ 0 ≤ w ∧ (w = 0 → u ≤ v) := by
  rcases e with ⟨y,a,rfl,h,rfl,rfl⟩|⟨x,y,h,rfl,rfl⟩
  · have := (z.seed_walk h).nonnegative pos
    have := q.range _ h.1
    omega
  · have p := z.edge_walk h
    exact ⟨Nat.le_of_lt (q.range _ h.1),Nat.le_of_lt (q.range _ h.2.1),
      p.nonnegative pos,fun ew => q.ordered x y (ew ▸ h)⟩

/-- At a port a fresh segment can start at any incident piece. At the
initial vertex it can also start with the initial unit of seed cost. -/
def Start (x : V) (a : Int) :=
  (z.port x ∧ Walk (q.net s) n (q.label x) a) ∨ (¬z.port s ∧ x = s ∧ a = 1)

def Progress (x : V) (a : Int) :=
  (∃ t, q.Start s x t ∧ t ≤ a+1) ∨
  (¬z.port x ∧ ∃ i y u v r c, q.Start s y u ∧ Walk (H i) y x v ∧ H i r x c ∧ u+v ≤ a+1)

theorem origin : q.Progress s s 0 := by
  by_cases h : z.port s
  · have e : q.net s n (q.label s) 1 :=
      .inl ⟨s,0,rfl,⟨h,.inl ⟨h,rfl,rfl⟩⟩,rfl,rfl⟩
    exact .inl ⟨1,.inl ⟨h,.one e⟩,Int.le_refl _⟩
  exact .inl ⟨1,.inr ⟨h,rfl,rfl⟩,Int.le_refl _⟩

theorem advance (opt : ∀ i, Attains (H i)) {i : I} {u v d c : Int} {r : V}
    (p : q.Start s y u) (w : Walk (H i) y x v) (last : H i r x c) (h : u+v ≤ d+1) :
    q.Progress s x d := by
  by_cases m : z.port x
  · obtain ⟨a,hx⟩ := opt i _ _ _ w
    have le := hx.2 _ w
    rcases p with ⟨b,t⟩|⟨b,rfl,rfl⟩
    · have e : q.net s (q.label y) (q.label x) a :=
        .inr ⟨_,_,⟨b,m,i,hx⟩,rfl,rfl⟩
      exact .inl ⟨_,.inl ⟨m,t.append (.one e)⟩,by omega⟩
    have e : q.net y n (q.label x) (a+1) :=
      .inl ⟨_,_,rfl,⟨m,.inr ⟨b,i,hx⟩⟩,rfl,rfl⟩
    exact .inl ⟨_,.inl ⟨m,.one e⟩,by omega⟩
  exact .inr ⟨m,i,y,u,v,r,c,p,w,last,h⟩

theorem follow (opt : ∀ i, Attains (H i)) (p : Walk G s x a) : q.Progress s x a := by
  apply p.snoc_induction (q.Progress s) (q.origin s)
  intro u v a b prev next
  obtain ⟨j,e⟩ := z.cover u v b next
  rcases prev with ⟨t,start,le⟩|⟨no,i,y,r,w,t,c,start,localWalk,last,le⟩
  · exact q.advance s opt start (.one e) e (by omega)
  have same := z.same i j _ _ _ _ _ last e no
  subst i
  exact q.advance s opt start (localWalk.append (.one e)) e (by omega)

theorem correct (dist : Realizes G δ) (opt : ∀ i, Attains (H i)) {i : Nat} (hi : i ≤ n) :
    Shortest (q.net s) n i (q.price s δ i) := by
  refine ⟨?_,fun _ p => q.lower _ dist p⟩
  by_cases e : i = n
  · subst i; rw [price,ite_eq_left rfl]; exact .nil _
  obtain ⟨m,h⟩ := q.image i (by omega)
  rcases q.follow s opt (dist s (q.rep i)).1 with ⟨a,t,le⟩|⟨no,_⟩
  · rcases t with ⟨_,p⟩|⟨no,eq,_⟩
    · rw [h] at p
      have low := q.lower s dist p
      have : q.price s δ i = a := by rw [price,ite_eq_right e] at low ⊢; omega
      rwa [this]
    exact (no (eq ▸ m)).elim
  exact (no m).elim

end Quotient
end Diameter
