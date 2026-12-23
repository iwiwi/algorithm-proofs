module

public import Fast.Cover

@[expose] public section
namespace Fast

/-- Distinct natural numbers through n have distinct images in the field. -/
def Large (F : Type) [Field F] (n : ℕ) :=
  ∀ a b : ℕ, a ≤ n → b ≤ n → (a:F) = (b:F) → a = b

variable {F : Type} [Field F]

theorem Large.mono {n m : ℕ} (h : Large F n) (hm : m ≤ n) : Large F m :=
  fun a b ha hb => h a b (ha.trans hm) (hb.trans hm)

theorem Large.two {n : ℕ} (h : Large F n) (hn : 2 ≤ n) : (2:F) ≠ 0 := by
  intro e
  have := h 2 0 hn (Nat.zero_le _) (by simpa)
  omega

namespace Letters
open Mat

abbrev Term (l q : ℕ) := Fin (l/2) → Option (Slot l q)
abbrev Class (l d : ℕ) := Finset (Fin l) × Fin ((2^(2*l)+1)*d)

variable {l q d : ℕ}

def la (F : Type) [Field F] (w : Label l q) (r : Fin (l/2)) :
    Option (Slot l q) → F
  | none => -(↑(2*r.val+1 : ℕ) : F)
  | some (i,a) => if a = w i then 1 else 0

def ra (F : Type) [Field F] (v : Label l q) (r : Fin (l/2))
    (d : Option (Slot l q)) : F :=
  (match d with
   | none => 1
   | some (i,a) => if a = v i then 1 else 0) / ((l:F) - ↑(2*r.val+1 : ℕ))

def lm (F : Type) [Field F] (l q : ℕ) : Mat F (Term l q) (Label l q) :=
  fun w t => ∏ r, la F w r (t r)

def rm (F : Type) [Field F] (l q : ℕ) : Mat F (Label l q) (Term l q) :=
  fun t v => ∏ r, ra F v r (t r)

theorem factor_one (v w : Label l q) (r : Fin (l/2)) :
    ∑ a, la F w r a * ra F v r a =
      (↑(common v w).card - ↑(2*r.val+1 : ℕ)) / ((l:F) - ↑(2*r.val+1 : ℕ)) := by
  simp only [ra,← mul_div_assoc,← Finset.sum_div,Fintype.sum_option,Fintype.sum_prod_type,
    la,mul_one,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_boole]
  simp only [common,sub_eq_neg_add]

theorem factor (v w : Label l q) :
    (lm F l q ⊚ rm F l q) w v =
    ∏ r : Fin (l/2), (↑(common v w).card - ↑(2*r.val+1 : ℕ)) /
      ((l:F) - ↑(2*r.val+1 : ℕ)) := by
  simp only [mul,lm,rm,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => la F w i a * ra F v i a)]
  simp only [factor_one]

theorem self (hf : Large F l) (v : Label l q) :
    (lm F l q ⊚ rm F l q) v v = 1 := by
  rw [factor]
  apply Finset.prod_eq_one
  intro r _
  rw [show (common v v).card = l by simp [common]]
  apply div_self
  apply sub_ne_zero.mpr
  intro e
  have := hf _ _ (le_refl _) (by omega) e
  omega

theorem support (hf : Large F l) (v w : Label l q)
    (h : idm F (Label l q) w v - (lm F l q ⊚ rm F l q) w v ≠ 0) :
    (common v w).card%2=0 := by
  have ne : v ≠ w := by
    rintro rfl
    simp [idm,self hf] at h
  have lt : (common v w).card < l := by
    have he := Finset.card_le_univ (common v w)
    rw [Fintype.card_fin] at he
    refine lt_of_le_of_ne he fun e => ne (funext fun i => ?_)
    have h' := (Finset.card_eq_iff_eq_univ (common v w)).mp (by simpa)
    exact (Finset.mem_filter.mp (show i ∈ common v w by rw [h']; simp)).2
  by_contra hn
  let r : Fin (l/2) := ⟨(common v w).card/2,by omega⟩
  have e : (lm F l q ⊚ rm F l q) w v = 0 := by
    rw [factor]
    apply Finset.prod_eq_zero (Finset.mem_univ r)
    rw [show 2*r.val+1 = (common v w).card by dsimp [r]; omega,sub_self,zero_div]
  simp [idm,ne,e] at h

/-- One class is charged for each common-position set and separator.
Every residual entry is assigned to exactly one suitable class. -/
theorem route (hl : l%2=1) (hf : Large F l) (hd : q^l * q^l < 2^d) :
    Nonempty (Routing F (Label l q) (Term l q) (Class l d) (Slot l q)) := by
  classical
  obtain ⟨b,h⟩ := sep_exists hd
  choose k hk using h
  let key (v w : Label l q) : Class l d := (common v w,k v w)
  let a (c : Class l d) (w v : Label l q) :=
    if key v w = c then idm F (Label l q) w v - (lm F l q ⊚ rm F l q) w v else 0
  refine ⟨⟨change hl,lm F l q,rm F l q,a,?_,?_⟩⟩
  · intro c
    apply aligned hl c.1 (b c.2)
    intro w v ha
    have e : key v w = c := by by_contra hn; simp [a,hn] at ha
    subst c
    simp only [a,ite_true] at ha
    exact ⟨rfl,support hf v w ha,hk v w⟩
  · intro w v
    simp [a]

theorem sizes (l q d : ℕ) :
    Fintype.card (Label l q) = q^l ∧ Fintype.card (Term l q) = (l*q+1)^(l/2) ∧
    Fintype.card (Class l d) = 2^l*((2^(2*l)+1)*d) ∧
    Fintype.card (Slot l q) = l*q := by
  simp [Label,Term,Class,Slot,Fintype.card_finset]

end Letters
end Fast
