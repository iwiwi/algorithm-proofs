module

public import Convolution.Determinacy
public import Convolution.Simulation
public import Convolution.Bounds

@[expose] public section
set_option autoImplicit false

/-! Transfer the loop and recursion bounds to the first-order machine.
Each branch constructs its own input. One unit of the recursive budget
is reserved for linking each child into the resulting list. -/

namespace MSSC
variable {A B C : Type} [Model A] [Model B] [Model C]

/-- Simulation on every representation of one input. -/
def Performs (p : Program) (x : A) (y : B) (t : Nat) :=
  ∀ d, fits x d → ∃ w, fits y w ∧ Time p d w t

namespace Performs

variable {p q : Program} {x : A} {y : B} {z : C} {a b : Nat}

theorem weaken (h : Performs p x y a) (e : a ≤ b) : Performs p x y b := by
  intro d hd
  obtain ⟨w,h,g⟩ := h d hd
  exact ⟨w,h,g.weaken e⟩

theorem pair (h : Performs p x y a) (g : Performs q x z b) :
    Performs (.pair p q) x (y,z) (a+b+1) := by
  intro d hd
  obtain ⟨u,hu,h⟩ := h d hd
  obtain ⟨v,hv,g⟩ := g d hd
  exact ⟨.pair u v,fits_pair hu hv,.pair h g (Nat.le_refl _)⟩

theorem seq (h : Performs p x y a) (g : Performs q y z b) :
    Performs (.seq p q) x z (a+b+1) := by
  intro d hd
  obtain ⟨u,hu,h⟩ := h d hd
  obtain ⟨v,hv,g⟩ := g u hu
  exact ⟨v,hv,.seq h g (Nat.le_refl _)⟩

theorem yes (h : Performs p x y a) (he : a+1 ≤ b) : Performs (.test p q) (x,true) y b := by
  intro d hd
  obtain ⟨u,v,rfl,hu,hv⟩ := hd
  obtain ⟨w,hw,h⟩ := h u hu
  rw [fits_bool.mp hv]
  exact ⟨w,hw,.yes h he⟩

theorem no (h : Performs q x y a) (he : a+1 ≤ b) : Performs (.test p q) (x,false) y b := by
  intro d hd
  obtain ⟨u,v,rfl,hu,hv⟩ := hd
  obtain ⟨w,hw,h⟩ := h u hu
  rw [fits_bool.mp hv]
  exact ⟨w,hw,.no h he⟩

theorem each {l : List B} {f : B → C} {c : B → Nat}
    (step : ∀ u ∈ l, Performs p (x,u) (f u) (c u)) :
    Performs (.each p) (x,l) (l.map f) (mass l (fun u => c u + 1) + 1) := by
  intro d hd
  obtain ⟨u,_,rfl,hu,⟨v,rfl,hv⟩⟩ := hd
  change Linked l v at hv
  change fits x u at hu
  induction hv with
  | nil => exact ⟨.nil,fits_nil,.empty (Nat.le_refl _)⟩
  | @cons y t l r hy _ ih =>
    obtain ⟨w,hw,h⟩ := step y (by simp) (.pair u t) (fits_pair hu hy)
    obtain ⟨z,hz,g⟩ := ih fun b hb => step b (List.mem_cons_of_mem y hb)
    exact ⟨.cons w z,fits_cons hw hz,.each h g (by simp only [mass_cons,Meter.link]; omega)⟩

theorem loop {s : Nat → B} {r : Nat} {c : Nat → Nat}
    (step : ∀ j < r, Performs p (x,j,s j) (s (j+1)) (c j)) :
    Performs (.loop p) (x,r,s 0) (s r) (mass (List.range r) (fun j => c j + bits j)+1) := by
  induction r with
  | zero =>
    intro d hd
    obtain ⟨u,_,rfl,_,v,w,rfl,hv,hw⟩ := hd
    rw [fits_nat.mp hv]
    exact ⟨w,hw,.zero (Nat.le_refl _)⟩
  | succ r ih =>
    intro d hd
    obtain ⟨u,_,rfl,hu,v,w,rfl,hv,hw⟩ := hd
    rw [fits_nat.mp hv]
    obtain ⟨t,ht,h⟩ := ih (fun j hj => step j (by omega))
      (.pair u (.pair (.num r) w)) (fits_pair hu (fits_pair (fits_nat.mpr rfl) hw))
    obtain ⟨z,hz,g⟩ := step r (Nat.lt_succ_self _) (.pair u (.pair (.num r) t))
      (fits_pair hu (fits_pair (fits_nat.mpr rfl) ht))
    exact ⟨z,hz,.loop h g (by simp only [List.range_succ,mass_append,mass_cons,mass_nil,Meter.counter]; omega)⟩

theorem forest {I : Type} {l : List I} {x : I → A} {y : I → B} {c : I → Nat}
    (step : ∀ j ∈ l, Performs (.tree p q) (x j) (y j) (c j - 1))
    (pos : ∀ j ∈ l, 0 < c j) :
    Performs (.forest p q) (l.map x) (l.map y) (mass l c + 1) := by
  intro d hd
  obtain ⟨u,rfl,hu⟩ := hd
  induction l generalizing u with
  | nil => cases hu; exact ⟨.nil,fits_nil,.nil (Nat.le_refl _)⟩
  | cons i l ih =>
    rw [List.map_cons] at hu
    cases hu with
    | @cons _ t _ r hi hl =>
      obtain ⟨w,hw,h⟩ := step i (by simp) t hi
      obtain ⟨z,hz,g⟩ := ih (fun j hj => step j (List.mem_cons_of_mem _ hj))
        (fun j hj => pos j (List.mem_cons_of_mem _ hj)) r hl
      have := pos i (by simp)
      exact ⟨.cons w z,fits_cons hw hz,.forest h g (by rw [mass_cons,Meter.link]; omega)⟩

end Performs
end MSSC
