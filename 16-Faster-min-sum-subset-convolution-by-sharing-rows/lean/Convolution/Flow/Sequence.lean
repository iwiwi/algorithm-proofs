module

public import Convolution.Flow.Storage
public import Convolution.Extras

@[expose] public section
set_option autoImplicit false

/-! Composition at a common ratio of work to peak storage. -/

namespace MSSC
variable {A B C : Type} [Model A] [Model B] [Model C]

/-- Simulation on every representation of one input. -/
def Renders (v : Nat) (p : Schedule) (x : A) (y : B) (t : Nat) :=
  ∀ d, fits x d → ∃ w, fits y w ∧ Allowance v p d w t

namespace Renders

variable {v : Nat} {p q : Schedule} {x : A} {y : B} {z : C} {a b : Nat}

theorem weaken (h : Renders v p x y a) (e : a ≤ b) : Renders v p x y b := by
  intro d hd
  obtain ⟨w,h,g⟩ := h d hd
  exact ⟨w,h,g.pad e⟩

theorem pair (h : Renders v p x y a) (g : Renders v q x z b) :
    Renders v (.pair p q) x (y,z) (a+b+1) := by
  intro d hd
  obtain ⟨u,hu,h⟩ := h d hd
  obtain ⟨v,hv,g⟩ := g d hd
  exact ⟨.pair u v,fits_pair hu hv,.pair h g (Nat.le_refl _)⟩

theorem seq (h : Renders v p x y a) (g : Renders v q y z b) :
    Renders v (.seq p q) x z (a+b+1) := by
  intro d hd
  obtain ⟨u,hu,h⟩ := h d hd
  obtain ⟨v,hv,g⟩ := g u hu
  exact ⟨v,hv,.seq h g (Nat.le_refl _)⟩

theorem yes (h : Renders v p x y a) (he : a+1 ≤ b) : Renders v (.test p q) (x,true) y b := by
  intro d hd
  obtain ⟨u,v,rfl,hu,hv⟩ := hd
  obtain ⟨w,hw,h⟩ := h u hu
  rw [fits_bool.mp hv]
  exact ⟨w,hw,.yes h he⟩

theorem no (h : Renders v q x y a) (he : a+1 ≤ b) : Renders v (.test p q) (x,false) y b := by
  intro d hd
  obtain ⟨u,v,rfl,hu,hv⟩ := hd
  obtain ⟨w,hw,h⟩ := h u hu
  rw [fits_bool.mp hv]
  exact ⟨w,hw,.no h he⟩

theorem each {l : List B} {f : B → C} {c : B → Nat}
    (step : ∀ u ∈ l, Renders v p (x,u) (f u) (c u)) :
    Renders v (.each p) (x,l) (l.map f) (mass l (fun u => c u + 1) + 1) := by
  intro d hd
  obtain ⟨u,_,rfl,hu,⟨v,rfl,hv⟩⟩ := hd
  change Linked l v at hv
  change fits x u at hu
  induction hv with
  | nil => exact ⟨.nil,fits_nil,.empty (Nat.le_refl _)⟩
  | @cons y t l r hy _ ih =>
    obtain ⟨w,hw,h⟩ := step y (by simp) (.pair u t) (fits_pair hu hy)
    obtain ⟨z,hz,g⟩ := ih fun b hb => step b (List.mem_cons_of_mem y hb)
    exact ⟨.cons w z,fits_cons hw hz,.each h g (by simp only [mass_cons]; omega)⟩

theorem loop {s : Nat → B} {r : Nat} {c : Nat → Nat}
    (step : ∀ j < r, Renders v p (x,j,s j) (s (j+1)) (c j)) :
    Renders v (.loop p) (x,r,s 0) (s r) (mass (List.range r) (fun j => c j + bits j)+1) := by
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
    exact ⟨z,hz,.loop h g (by simp only [List.range_succ,mass_append,mass_cons,mass_nil]; omega)⟩

theorem relax {w : Nat} (h : Renders v p x y a) (hv : v ≤ w) : Renders w p x y a := by
  intro d hd
  obtain ⟨u,hu,hp⟩ := h d hd
  exact ⟨u,hu,hp.relax hv⟩

end Renders

theorem Performs.act {p : Program} {x : A} {y : B} {a v : Nat} (h : Performs p x y a) :
    Renders v (.localRun p) x y a := by
  intro d hd
  obtain ⟨u,hu,hp⟩ := h d hd
  exact ⟨u,hu,.localRun hp (Run.space hp)⟩

end MSSC
