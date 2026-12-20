module

public import Coord.Quantile

/-! # Restoring a list of coordinates and computing nominal means -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

variable {S : Nat} {μ : Law S} {l k : List (Fin S)} {F G : Obs S}

def restore (μ : Law S) (l : List (Fin S)) : Law S :=
  fun i => if i ∈ l then unifLaw else μ i

theorem restore_nil (μ : Law S) : restore μ [] = μ := by funext i; simp [restore]

theorem restore_cons (μ : Law S) (i : Fin S) (l : List (Fin S)) :
    restore μ (i::l) = fun j => if j=i then unifLaw else restore μ l j := by
  funext j; by_cases he : j=i <;> simp [restore,he]

theorem restore_prob (hm : IsLaw μ) (l : List (Fin S)) : IsLaw (restore μ l) := by
  intro i; unfold restore; split
  · exact unifLaw_isProb
  · exact hm i

theorem restore_uniform (μ : Law S) (l : List (Fin S)) : Uniform (restore μ l) l :=
  fun i hi => by simp [restore,hi]

def Reads (F : Obs S) (l : List (Fin S)) :=
  ∀ i, i ∉ l → ∀ x v, F (setCoord x i v) = F x

namespace Reads

theorem or (hf : Reads F l) (hg : Reads G k) : Reads (fun x => F x || G x) (l++k) := by
  intro i hi x v
  simp only [hf i (fun h => hi (List.mem_append_left _ h)),hg i (fun h => hi (List.mem_append_right _ h))]

theorem and (hf : Reads F l) (hg : Reads G k) : Reads (fun x => F x && G x) (l++k) := by
  intro i hi x v
  simp only [hf i (fun h => hi (List.mem_append_left _ h)),hg i (fun h => hi (List.mem_append_right _ h))]

theorem not (hf : Reads F l) : Reads (fun x => !F x) l :=
  fun i hi x v => by simp only [hf i hi x v]

theorem switch (c : Scope S) (o : Bool) (a : Switch S) : Reads (a.bit c o) a.touch := by
  intro i hi x v
  cases a with
  | fixed => rfl
  | site j =>
    have hj : j ≠ i := by intro h; subst j; exact hi (List.mem_singleton_self _)
    simp only [Switch.bit,setCoord,hj,↓reduceIte]

theorem guard (c : Scope S) (o : Bool) (a : Guard S) :
    Reads (a.bit c o) a.t.touch := by
  intro i hi x v
  simp only [Triple.touch,List.mem_append] at hi
  simp only [Guard.bit,Triple.val,
    switch c o a.t.a i (fun h => hi (.inl (.inl h))),
    switch c o a.t.b i (fun h => hi (.inl (.inr h))),
    switch c o a.t.e i (fun h => hi (.inr h))]

theorem fix (hf : Reads F l) (hm : IsLaw μ) (hl : Uniform μ l) (k : List (Fin S)) :
    P (restore μ k) F = P μ F := by
  induction k with
  | nil => rw [restore_nil]
  | cons i k ih =>
    rw [restore_cons]
    by_cases he : i ∈ l
    · have h0 : restore μ k i = unifLaw := by unfold restore; split; rfl; exact hl i he
      have h1 : (fun j => if j=i then unifLaw else restore μ k j) = restore μ k := by
        funext j; by_cases e : j=i <;> simp [e,h0]
      rw [h1,ih]
    · unfold P
      rw [redraw_with (restore_prob hm k) i]
      have ha : ∀ x, sumFinRat (fun v => unifLaw v * indBool (F (setCoord x i v))) =
          indBool (F x) := by
        intro x; simp only [hf i he x,sumFinRat_mul_right,unifLaw_isProb.2,Rat.one_mul]
      rw [expProd_congr _ _ _ ha]; exact ih

theorem nominal_eq (hf : Reads F l) (hm : IsLaw μ) (hl : Uniform μ l) :
    P μ F = P (nominal S) F := by
  have he : restore μ (List.finRange S) = nominal S := by
    funext i; simp [restore,nominal]
  rw [←he,hf.fix hm hl]

end Reads

def Exact (F : Obs S) (l : List (Fin S)) (p : Rat) :=
  ∀ {μ : Law S}, IsLaw μ → Uniform μ l → P μ F = p

theorem Guard.Fits.exact {c : Scope S} {o : Bool} {J : Guard S} {p : Rat} (h : J.Fits c o p) :
    Exact (J.bit c o) J.t.touch p := fun hm hu => h.mass hm hu

theorem Exact.nom {p : Rat} (h : Exact F l p) : P (nominal S) F = p := h nominal_ok (fun _ _ => rfl)

theorem Exact.neg {p : Rat} (h : Exact F l p) : Exact (fun x => !F x) l (1-p) := by
  intro μ hm hl; rw [P_not hm,h hm hl]

theorem Exact.widen {p : Rat} (h : Exact F l p) (he : ∀ i ∈ l, i ∈ k) : Exact F k p :=
  fun hm hl => h hm (fun i hi => hl i (he i hi))

theorem Exact.app_left {p : Rat} (h : Exact F l p) (k : List (Fin S)) : Exact F (l++k) p :=
  h.widen (fun _ hi => List.mem_append_left _ hi)

theorem Exact.app_right {p : Rat} (h : Exact F k p) (l : List (Fin S)) : Exact F (l++k) p :=
  h.widen (fun _ hi => List.mem_append_right _ hi)

theorem Reads.exact (hf : Reads F l) : Exact F l (P (nominal S) F) :=
  fun hm hl => hf.nominal_eq hm hl

end Coordinated
