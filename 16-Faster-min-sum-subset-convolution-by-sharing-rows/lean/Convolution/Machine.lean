module

public import Convolution.Sequence

@[expose] public section
set_option autoImplicit false

/-! A costed computation carries its finite first-order program,
independent of the instance and of all size and cost bounds. -/

namespace MSSC

variable {A B C I J : Type} [Model A] [Model B] [Model C] {n m b c u v : I → Nat} {x : I → A} {y : I → B}
    {z : I → C}

/-- The multiplicative polynomial has one exponent for the whole family. -/
structure Work (n : I → Nat) (x : I → A) (y : I → B) (b : I → Nat) where
  program : Program
  realized : ∃ (e : Nat), ∀ i, Performs program (x i) (y i) ((n i + 2)^e * (b i + 1))

/-- A computed value with an auxiliary mathematical estimate. -/
structure Certified (T : Type) (bound : Prop) where
  value : T
  fact : bound

namespace Work

theorem bound_of_run (p : Program) {t : I → Nat} (h : ∀ i, Performs p (x i) (y i) (t i))
    (w : Within n t b) : ∃ e, ∀ i, Performs p (x i) (y i) ((n i + 2)^e * (b i + 1)) := by
  obtain ⟨e,w⟩ := w
  exact ⟨e,fun i => (h i).weaken (w i)⟩

def atom (x : I → A) {f : A → B} {t : A → Nat} (op : Implements f t) :
    Work n x (fun i => f (x i)) (fun i => t (x i)) := by
  obtain ⟨inst,h⟩ := op
  refine ⟨.atom inst,0,fun i v hv => ?_⟩
  obtain ⟨hm,he⟩ := h _ _ hv
  exact ⟨_,hm,.atom inst (by simp [Meter.bill,he])⟩

theorem add_time (n b c : I → Nat) (d e : Nat) :
    Within n (fun i => (n i+2)^d * (b i+1) + (n i+2)^e * (c i+1) + 1)
      (fun i => b i + c i + 1) := by
  apply Within.plus
  · exact ⟨d,fun i => Nat.mul_le_mul_left _ (by dsimp only; omega)⟩
  · exact ⟨e,fun i => Nat.mul_le_mul_left _ (by dsimp only; omega)⟩

def pair (h : Work n x y b) (g : Work n x z c) :
    Work n x (fun i => (y i,z i)) (fun i => b i + c i + 1) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,g⟩ := g
  refine ⟨.pair p q,?_⟩
  obtain ⟨d,h⟩ := h
  obtain ⟨e,g⟩ := g
  exact bound_of_run (.pair p q) (fun i => .pair (h i) (g i)) (add_time n b c d e)

def bind (h : Work n x y b) (g : Work n y z c) :
    Work n x z (fun i => b i + c i + 1) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,g⟩ := g
  refine ⟨.seq p q,?_⟩
  obtain ⟨d,h⟩ := h
  obtain ⟨e,g⟩ := g
  exact bound_of_run (.seq p q) (fun i => .seq (h i) (g i)) (add_time n b c d e)

def restrict (f : J → I) (h : Work n x y b) : Work (n ∘ f) (x ∘ f) (y ∘ f) (b ∘ f) := by
  refine ⟨h.program,?_⟩
  obtain ⟨e,h⟩ := h.realized
  exact ⟨e,fun j => h (f j)⟩

def rebase (h : Work m x y b) (w : Poly n m) : Work n x y b := by
  obtain ⟨p,h⟩ := h
  refine ⟨p,?_⟩
  obtain ⟨d,h⟩ := h
  exact bound_of_run p h (.ofFactor ((w.add (.const 2)).pow d) (fun _ => Nat.le_refl _))

def budget (h : Work n x y b) (w : Within n b c) : Work n x y c := by
  obtain ⟨p,h⟩ := h
  refine ⟨p,?_⟩
  obtain ⟨d,h⟩ := h
  exact bound_of_run p h (Within.trans ⟨d,fun _ => Nat.le_refl _⟩ w)

def test {cond : I → Bool}
    (h : Work (fun i : {i // cond i = true} => n i) (fun i => x i) (fun i => y i) (fun i => b i))
    (g : Work (fun i : {i // cond i = false} => n i) (fun i => x i) (fun i => y i) (fun i => b i)) :
    Work n (fun i => (x i,cond i)) y b := by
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

omit [Model A] in
theorem list_cost (l : List A) (t w : A → Nat) (k : Nat) (hw : ∀ a, 1 ≤ w a) :
    mass l (fun a => k * (t a + 1) + w a) + 1 ≤
      (k + 1) * (mass l (fun a => t a + w a) + 1) := by
  have hm : mass l (fun a => k * (t a + 1) + w a) ≤
      mass l (fun a => (k+1) * (t a + w a)) := by
    apply mass_le
    intro a _
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hw a) _))
      (Nat.le_add_left _ _)
  rw [mass_mul_left] at hm
  rw [Nat.mul_add, Nat.mul_one]
  omega

def each {l : I → List B} {f : I → B → C} {t : I → B → Nat}
    (h : Work (fun p : AtList l => n p.1) (fun p => (x p.1, p.2.val))
        (fun p => f p.1 p.2.val) (fun p => t p.1 p.2.val)) :
    Work n (fun i => (x i, l i)) (fun i => (l i).map (f i))
        (fun i => mass (l i) (fun a => t i a + 1)) := by
  obtain ⟨p,h⟩ := h
  refine ⟨.each p,?_⟩
  obtain ⟨d,h⟩ := h
  apply bound_of_run (.each p) (t := fun i =>
    mass (l i) (fun a => (n i+2)^d * (t i a + 1) + 1) + 1)
  · exact fun i => .each (c := fun a => (n i+2)^d * (t i a + 1))
      (fun a ha => h ⟨i,a,ha⟩)
  · exact .ofFactor ((((Poly.base n).add (.const 2)).pow d).add (.const 1))
      (fun i => list_cost _ (t i) (fun _ => 1) _ (fun _ => Nat.le_refl _))

def loop {r : I → Nat} {s : I → Nat → B} {t : I → Nat → Nat}
    (h : Work (fun p : (i : I) × Fin (r i) => n p.1)
        (fun p => (x p.1, p.2.val, s p.1 p.2.val))
        (fun p => s p.1 (p.2.val+1)) (fun p => t p.1 p.2.val)) :
    Work n (fun i => (x i, r i, s i 0)) (fun i => s i (r i))
        (fun i => mass (List.range (r i)) (fun j => t i j + bits j)) := by
  obtain ⟨p,h⟩ := h
  refine ⟨.loop p,?_⟩
  obtain ⟨d,h⟩ := h
  apply bound_of_run (.loop p) (t := fun i =>
    mass (List.range (r i)) (fun j => (n i+2)^d * (t i j + 1) + bits j) + 1)
  · exact fun i => .loop (s := s i) (c := fun j => (n i+2)^d * (t i j + 1))
      (fun j hj => h ⟨i,j,hj⟩)
  · exact .ofFactor ((((Poly.base n).add (.const 2)).pow d).add (.const 1))
      (fun i => list_cost _ (t i) bits _ (fun _ => by unfold bits; omega))

theorem tree_time (d e u v a b : Nat) (h : 1 + u + v + a ≤ b) :
    3 + d * (u+1) + e * (v+1) + (d+e+3)*a ≤ (d+e+3)*b := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left (d+e+3) h)
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

def recurse (l : I → List I) (h : Work n x (fun i => (l i).map x) u)
    (g : Work n (fun i => (x i,(l i).map y)) y v)
    (scale : ∀ i, ∀ j ∈ l i, n j = n i)
    (w : ∀ i, 1 + u i + v i + mass (l i) b ≤ b i) : Work n x y b := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,g⟩ := g
  refine ⟨.tree p q,?_⟩
  obtain ⟨d,h⟩ := h
  obtain ⟨e,g⟩ := g
  let K (a : Nat) := (a+2)^d + (a+2)^e + 3
  have H : Poly n (fun i => K (n i)) :=
    ((((Poly.base n).add (.const 2)).pow d).add
      (((Poly.base n).add (.const 2)).pow e)).add (.const 3)
  apply bound_of_run (.tree p q) (t := fun i => K (n i) * b i - 1) _
    (.ofFactor H (fun i => Nat.le_trans (Nat.sub_le _ _)
      (Nat.mul_le_mul_left _ (Nat.le_succ _))))
  intro i
  induction r : b i using Nat.strongRecOn generalizing i with
  | ind r ih =>
    subst r
    have recs : Performs (.forest p q) ((l i).map x) ((l i).map y)
        (mass (l i) (fun j => K (n i) * b j) + 1) := by
      apply Performs.forest
      · intro j hj
        rw [← scale i j hj]
        have hj' := mass_mem_le hj b
        have hw := w i
        exact ih (b j) (by omega) j rfl
      · intro j _
        have he := w j
        exact Nat.mul_pos (by unfold K; omega) (by omega)
    intro a ha
    obtain ⟨c,hc,hp⟩ := h i a ha
    obtain ⟨r,hr,ht⟩ := recs c hc
    obtain ⟨z,hz,hq⟩ := g i (.pair a r) (fits_pair ha hr)
    refine ⟨z,hz,.tree hp ht hq ?_⟩
    rw [mass_mul_left]
    have he := tree_time ((n i+2)^d) ((n i+2)^e) _ _ _ _ (w i)
    unfold K
    rw [Meter.link]
    omega

end Work
end MSSC
