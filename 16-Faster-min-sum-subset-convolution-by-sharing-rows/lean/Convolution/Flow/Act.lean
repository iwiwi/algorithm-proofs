module

public import Convolution.Flow.Sequence

@[expose] public section
set_option autoImplicit false

/-! A costed computation carries its finite first-order schedule,
independent of the instance and of all size and cost bounds. -/

namespace MSSC

variable {A B C I J : Type} [Model A] [Model B] [Model C] {n m a b c v : I → Nat} {x : I → A} {y : I → B}
    {z : I → C}

/-- The multiplicative polynomial has one exponent for the whole family. -/
structure Act (n v : I → Nat) (x : I → A) (y : I → B) (b : I → Nat) where
  schedule : Schedule
  realized : ∃ (e : Nat), ∀ i, Renders (v i) schedule (x i) (y i) ((n i + 2)^e * (b i + 1))

namespace Act

theorem bound_of_run (p : Schedule) {t : I → Nat} (h : ∀ i, Renders (v i) p (x i) (y i) (t i))
    (w : Within n t b) : ∃ e, ∀ i, Renders (v i) p (x i) (y i) ((n i + 2)^e * (b i + 1)) := by
  obtain ⟨e,w⟩ := w
  exact ⟨e,fun i => (h i).weaken (w i)⟩

def pair (h : Act n v x y b) (g : Act n v x z c) :
    Act n v x (fun i => (y i,z i)) (fun i => b i + c i + 1) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,g⟩ := g
  refine ⟨.pair p q,?_⟩
  obtain ⟨d,h⟩ := h
  obtain ⟨e,g⟩ := g
  exact bound_of_run (.pair p q) (fun i => .pair (h i) (g i)) (Work.add_time n b c d e)

def bind (h : Act n v x y b) (g : Act n v y z c) :
    Act n v x z (fun i => b i + c i + 1) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,g⟩ := g
  refine ⟨.seq p q,?_⟩
  obtain ⟨d,h⟩ := h
  obtain ⟨e,g⟩ := g
  exact bound_of_run (.seq p q) (fun i => .seq (h i) (g i)) (Work.add_time n b c d e)

def restrict (f : J → I) (h : Act n v x y b) : Act (n ∘ f) (v ∘ f) (x ∘ f) (y ∘ f) (b ∘ f) := by
  refine ⟨h.schedule,?_⟩
  obtain ⟨e,h⟩ := h.realized
  exact ⟨e,fun j => h (f j)⟩

def rebase (h : Act m v x y b) (w : Poly n m) : Act n v x y b := by
  obtain ⟨p,h⟩ := h
  refine ⟨p,?_⟩
  obtain ⟨d,h⟩ := h
  exact bound_of_run p h (.ofFactor ((w.add (.const 2)).pow d) (fun _ => Nat.le_refl _))

def budget (h : Act n v x y b) (w : Within n b c) : Act n v x y c := by
  obtain ⟨p,h⟩ := h
  refine ⟨p,?_⟩
  obtain ⟨d,h⟩ := h
  exact bound_of_run p h (Within.trans ⟨d,fun _ => Nat.le_refl _⟩ w)

def test {cond : I → Bool}
    (h : Act (fun i : {i // cond i = true} => n i) (fun i => v i) (fun i => x i) (fun i => y i) (fun i => b i))
    (g : Act (fun i : {i // cond i = false} => n i) (fun i => v i) (fun i => x i) (fun i => y i) (fun i => b i)) :
    Act n v (fun i => (x i,cond i)) y b := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,g⟩ := g
  refine ⟨.test p q,?_⟩
  obtain ⟨d,h⟩ := h
  obtain ⟨e,g⟩ := g
  refine bound_of_run (.test p q) (t := fun i =>
    (n i+2)^d * (b i+1) + (n i+2)^e * (b i+1) + 1) ?_
      (Within.plus ⟨d,fun _ => Nat.le_refl _⟩ ⟨e,fun _ => Nat.le_refl _⟩)
  intro i
  cases he : cond i
  · exact .no (g ⟨i,he⟩) (Nat.add_le_add_right (Nat.le_add_left _ _) _)
  · exact .yes (h ⟨i,he⟩) (Nat.add_le_add_right (Nat.le_add_right _ _) _)

def each {l : I → List B} {f : I → B → C} {t : I → B → Nat}
    (h : Act (fun p : AtList l => n p.1) (fun p => v p.1) (fun p => (x p.1, p.2.val))
        (fun p => f p.1 p.2.val) (fun p => t p.1 p.2.val)) :
    Act n v (fun i => (x i, l i)) (fun i => (l i).map (f i))
        (fun i => mass (l i) (fun a => t i a + 1)) := by
  obtain ⟨p,h⟩ := h
  refine ⟨.each p,?_⟩
  obtain ⟨d,h⟩ := h
  apply bound_of_run (.each p) (t := fun i =>
    mass (l i) (fun a => (n i+2)^d * (t i a + 1) + 1) + 1)
  · exact fun i => .each (c := fun a => (n i+2)^d * (t i a + 1))
      (fun a ha => h ⟨i,a,ha⟩)
  · exact .ofFactor ((((Poly.base n).add (.const 2)).pow d).add (.const 1))
      (fun i => Work.list_cost _ (t i) (fun _ => 1) _ (fun _ => Nat.le_refl _))

def loop {r : I → Nat} {s : I → Nat → B} {t : I → Nat → Nat}
    (h : Act (fun p : (i : I) × Fin (r i) => n p.1) (fun p => v p.1)
        (fun p => (x p.1, p.2.val, s p.1 p.2.val))
        (fun p => s p.1 (p.2.val+1)) (fun p => t p.1 p.2.val)) :
    Act n v (fun i => (x i, r i, s i 0)) (fun i => s i (r i))
        (fun i => mass (List.range (r i)) (fun j => t i j + bits j)) := by
  obtain ⟨p,h⟩ := h
  refine ⟨.loop p,?_⟩
  obtain ⟨d,h⟩ := h
  apply bound_of_run (.loop p) (t := fun i =>
    mass (List.range (r i)) (fun j => (n i+2)^d * (t i j + 1) + bits j) + 1)
  · exact fun i => .loop (s := s i) (c := fun j => (n i+2)^d * (t i j + 1))
      (fun j hj => h ⟨i,j,hj⟩)
  · exact .ofFactor ((((Poly.base n).add (.const 2)).pow d).add (.const 1))
      (fun i => Work.list_cost _ (t i) bits _ (fun _ => by unfold bits; omega))

def relax {w : I → Nat} (h : Act n v x y b) (hv : ∀ i, v i ≤ w i) : Act n w x y b := by
  refine ⟨h.schedule,?_⟩
  obtain ⟨e,g⟩ := h.realized
  exact ⟨e,fun i => (g i).relax (hv i)⟩

end Act

def Work.act (h : Work n x y b) (v : I → Nat) : Act n v x y b := by
  refine ⟨.localRun h.program,?_⟩
  obtain ⟨e,g⟩ := h.realized
  exact ⟨e, fun i => (g i).act⟩

def Fast.act (h : Fast n x y) (v b : I → Nat) : Act n v x y b := (h.work b).act v

def Act.weaken (h : Act n v x y a) (le : ∀ i, a i ≤ b i) : Act n v x y b :=
  h.budget (Within.by_le le)

def Act.change (h : Act n v x y a) {y' : I → B} (e : ∀ i, y i = y' i) :
    Act n v x y' a := funext e ▸ h

def Act.pull (h : Act n v x y a) (p : J → I) :
    Act (fun j => n (p j)) (fun j => v (p j)) (fun j => x (p j)) (fun j => y (p j)) (fun j => a (p j)) :=
  Act.restrict p h

def Act.kpair (hy : Act n v x y a) (hz : Act n v x z b)
    (ha : Within n a c) (hb : Within n b c) :
    Act n v x (fun i => (y i, z i)) c := (hy.pair hz).budget (ha.plus hb)

def Act.seq (hy : Act n v x y a) (hz : Act n v y z b)
    (ha : Within n a c) (hb : Within n b c) :
    Act n v x z c := (hy.bind hz).budget (ha.plus hb)

def Act.keep (hy : Act n v x y a) :
    Act n v x (fun i => (x i, y i)) a :=
  ((Work.id x).act v).kpair hy ((Poly.const 1).within _) (.refl _ _)

def Act.thenDo (hy : Act n v x y a) (hz : Act n v y z a) :
    Act n v x z a := hy.seq hz (.refl _ _) (.refl _ _)

def Act.save (hy : Act n v x y a)
    (hz : Act n v (fun i => (x i,y i)) z a) : Act n v x z a := hy.keep.thenDo hz

def Act.finish (hy : Act n v x y a) (hz : Fast n y z) : Act n v x z a :=
  hy.thenDo (hz.act v a)

def Act.both (h : Act n v x y b) (g : Act n v x z b) :
    Act n v x (fun i => (y i,z i)) b := h.kpair g (.refl _ _) (.refl _ _)

def Fast.beforeAct (h : Fast n x y) (g : Act n v y z b) : Act n v x z b :=
  (h.act v b).thenDo g

end MSSC
