module

public import Fast.Rate

@[expose] public section
namespace Fast
open Mat

abbrev Bit := ZMod 2
abbrev Bits (I : Type) := I → Bit

theorem bit_alt (x : Bit) : x = 0 ∨ x = 1 :=
  (by decide : ∀ y : Bit, y = 0 ∨ y = 1) x

@[simp] theorem bit_twice (x : Bit) : x+x = 0 := by
  rw [← two_mul, show (2:Bit) = 0 by decide,zero_mul]

@[simp] theorem bits_twice {I : Type} (x : Bits I) : x+x = 0 := by
  funext i; exact bit_twice (x i)

variable {F I J A : Type} [Field F]

/-- Character of the binary additive group in an odd-characteristic field. -/
def chi (F : Type) [Field F] (x : Bit) : F := if x = 0 then 1 else -1

@[simp] theorem chi_zero : chi F 0 = 1 := by simp [chi]
@[simp] theorem chi_one : chi F 1 = -1 := by simp [chi]

theorem chi_add (x y : Bit) : chi F (x+y) = chi F x * chi F y := by
  rcases bit_alt x with rfl|rfl <;> rcases bit_alt y with rfl|rfl <;> simp

@[simp] theorem chi_sq (x : Bit) : chi F x * chi F x = 1 := by rw [← chi_add]; simp

theorem chi_sum [Fintype I] (x : I → Bit) : chi F (∑ i, x i) = ∏ i, chi F (x i) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,chi_add,ih]

def dot [Fintype I] (x y : Bits I) : Bit := ∑ i, x i * y i

theorem dot_comm [Fintype I] (x y : Bits I) : dot x y = dot y x := by
  apply Fintype.sum_congr
  intro i; rw [mul_comm]

theorem dot_add [Fintype I] (x y z : Bits I) : dot (x+y) z = dot x z + dot y z := by
  simp [dot,add_mul,Finset.sum_add_distrib]

theorem dot_add_right [Fintype I] (x y z : Bits I) : dot x (y+z) = dot x y + dot x z := by
  simp [dot,mul_add,Finset.sum_add_distrib]

@[simp] theorem dot_zero [Fintype I] (x : Bits I) : dot x 0 = 0 := by simp [dot]
@[simp] theorem zero_dot [Fintype I] (x : Bits I) : dot 0 x = 0 := by simp [dot]

def walsh (F I : Type) [Field F] [Fintype I] : Mat F (Bits I) (Bits I) :=
  fun x y => chi F (dot x y)

def smallWalsh (F : Type) [Field F] : Mat F Bit Bit := fun x y => chi F (x*y)

theorem walsh_power [Fintype I] : walsh F I = Mat.power I (smallWalsh F) := by
  funext x y
  exact chi_sum _

theorem naive (F I : Type) [Field F] [Fintype I] [DecidableEq I] :
    Rate (walsh F I) (Fintype.card I*3) := by
  rw [walsh_power]
  apply Rate.power
  have he := Rate.dense (smallWalsh F)
  rwa [show Fintype.card Bit = 2 by exact ZMod.card _] at he

variable [Fintype I] [DecidableEq I]

theorem ortho (h2 : (2:F) ≠ 0) {x : Bits I} (hx : x ≠ 0) :
    ∑ i : Bits I, chi F (dot x i) = 0 := by
  have : ∃ j, x j ≠ 0 := by
    by_contra! he
    exact hx (funext he)
  obtain ⟨j,hj⟩ := this
  have h1 := (bit_alt (x j)).resolve_left hj
  let e : Bits I := fun i => if i = j then 1 else 0
  have h : dot x e = 1 := by simp [dot,e,mul_ite,h1]
  have he := Equiv.sum_comp (Equiv.addRight e) (fun i => chi F (dot x i))
  change (∑ i, chi F (dot x (i+e))) = (∑ i, chi F (dot x i)) at he
  simp only [dot_add_right,h,chi_add,chi_one,mul_neg_one,
    Finset.sum_neg_distrib] at he
  apply (mul_eq_zero.mp (show 2 * (∑ i : Bits I, chi F (dot x i)) = 0 by
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp he)).resolve_left h2

theorem walsh_sq (h2 : (2:F) ≠ 0) (x y : Bits I) :
    (walsh F I ⊚ walsh F I) x y =
      if x = y then (Fintype.card (Bits I) : F) else 0 := by
  unfold mul walsh
  have e : ∀ i, chi F (dot x i) * chi F (dot i y) = chi F (dot (x+y) i) :=
    fun i => by rw [dot_comm i y,← chi_add,dot_add]
  simp only [e]
  by_cases hx : x = y
  · subst y; simp
  · rw [ite_eq_right hx]
    apply ortho h2
    intro he
    apply hx
    have hz := congrArg (fun z => z+y) he
    simpa [add_assoc] using hz

theorem shifted (h2 : (2:F) ≠ 0) (d : Bits I) (x : Bits I → F) (i : Bits I) :
    act (walsh F I) (fun j => chi F (dot d j) * act (walsh F I) x j) i =
      (Fintype.card (Bits I) : F) * x (i+d) := by
  have e : act (walsh F I) (fun j => chi F (dot d j) * act (walsh F I) x j) i =
      act (walsh F I) (act (walsh F I) x) (i+d) := by
    unfold act walsh
    simp only [dot_add,chi_add,mul_assoc]
  rw [e,← act_mul]
  simp [act,walsh_sq h2,ite_mul]

omit [DecidableEq I] in
theorem dot_equiv [Fintype J] (e : J ≃ I) (x y : Bits J) :
    dot (fun i => x (e.symm i)) (fun i => y (e.symm i)) = dot x y :=
  Equiv.sum_comp e.symm (fun j => x j * y j)

theorem walsh_rate_equiv [Fintype J] [DecidableEq J] {c : ℕ}
    (e : J ≃ I) (h : Rate (walsh F I) c) : Rate (walsh F J) c := by
  apply h.eq (Equiv.arrowCongr e (Equiv.refl Bit))
  intro x y
  exact congrArg (chi F) (dot_equiv e x y).symm

end Fast
