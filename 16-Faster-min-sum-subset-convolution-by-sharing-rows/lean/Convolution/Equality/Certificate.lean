module

public import Convolution.Equality.Core

@[expose] public section
set_option autoImplicit false

/-!
A certificate for a single cell. Six weighted sums over the passing pairs
give the exact sum of squared residuals. Thus certifying zero needs no
assumption on which side of a target the failed equalities lie.
-/

namespace MSSC
variable {A : Type}

theorem nonneg_total_zero {l : List A} {f : A → Int} (h : ∀ u ∈ l, 0 ≤ f u) :
    total l f = 0 ↔ ∀ u ∈ l, f u = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := h a (by simp)
    have h₂ := fun u hu => h u (List.mem_cons_of_mem a hu)
    have h₃ := total_le (f := fun _ => 0) h₂
    rw [total_zero] at h₃
    rw [total_cons,List.forall_mem_cons,← ih h₂]
    omega

def energy (z c x y xx xy yy : Int) :=
  xx + yy + 2*xy - 2*z*(x+y) + z*z*c

namespace Chart

def certificate (q : Chart) (L : Nat) (z : Cell) :=
  energy (q.target z) (q.moment L 0 0 z) (q.moment L 1 0 z) (q.moment L 0 1 z)
    (q.moment L 2 0 z) (q.moment L 1 1 z) (q.moment L 0 2 z)

def loss (q : Chart) (L : Nat) (z : Cell) (u : Pair) :=
  if q.test L z u then q.residual z u * q.residual z u else 0

theorem energy_eq (q : Chart) (L : Nat) (z : Cell) :
    q.certificate L z = total (cuts z.2 q.plan.x) (q.loss L z) := by
  simp only [certificate,energy,moment,← total_mul_left,← total_add,← total_sub]
  apply total_congr
  intro u _
  by_cases h : q.test L z u
  · simp [h,loss,residual,Int.pow_succ]
    grind
  · simp [h,loss]

theorem loss_nonneg (q : Chart) (L : Nat) (z : Cell) (u : Pair) :
    0 ≤ q.loss L z u := by
  unfold loss
  split
  · by_cases h : 0 ≤ q.residual z u
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -q.residual z u := by omega
      simpa [Int.neg_mul,Int.mul_neg] using Int.mul_nonneg hn hn
  · exact Int.le_refl _

theorem certified (q : Chart) (L : Nat) (z : Cell) :
    q.certificate L z = 0 ↔ ∀ u ∈ cuts z.2 q.plan.x,
      q.test L z u → q.x z u + q.y z u = q.target z := by
  rw [energy_eq,nonneg_total_zero (fun u _ => loss_nonneg q L z u)]
  constructor
  · intro h u hu e
    have hh := h u hu
    simp only [loss,e,↓reduceIte,Int.mul_eq_zero,or_self,residual] at hh
    omega
  · intro h u hu
    by_cases e : q.test L z u
    · simp [loss,e,residual,h u hu e]
    · simp [loss,e]

theorem count_of_certificate {q : Chart} {L : Nat} {z : Cell}
    (h : q.certificate L z = 0) : q.moment L 0 0 z = q.count z := by
  apply total_congr
  intro u hu
  by_cases e : q.test L z u
  · simp [e,(q.certified L z).mp h _ hu e]
  · have ne : q.x z u + q.y z u ≠ q.target z := fun h => e (q.always _ _ _ h)
    simp [e,ne]

def falseHit (q : Chart) (L : Nat) (z : Cell) (u : Pair) :=
  q.test L z u ∧ q.x z u + q.y z u ≠ q.target z
instance (q : Chart) (L : Nat) (z : Cell) (u : Pair) :
    Decidable (q.falseHit L z u) := by unfold falseHit; infer_instance

theorem fail_union (q : Chart) (L : Nat) (z : Cell) :
    hit (q.certificate L z ≠ 0) ≤ mass (cuts z.2 q.plan.x) (fun u => hit (q.falseHit L z u)) := by
  apply union_cost
  intro h
  rw [Ne,q.certified] at h
  apply Classical.byContradiction; intro h'
  exact h (fun u hu e => Decidable.byContradiction fun ne => h' ⟨u,hu,e,ne⟩)

end Chart
end MSSC
