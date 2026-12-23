module

public import Convolution.Digits.Divide

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Every internal level on either leg of the conversion has the
same total width as the root. The unit width can be an arbitrary
natural. The program receives its header and charges its arithmetic. -/

namespace MSSC.Heavy

abbrev traffic {I : Type} (q : I → Digit) := fun i => 2^(q i).n * (q i).w
def span (u t j : Nat) := 2^(t-j)*u
def conversion (q : Digit) (u t j : Nat) := 2^q.n * span u t j

structure DigitTree {I A : Type} [Model A] (n : I → Nat) (x : I → A)
    (q : I → Digit) (t u : I → Nat) where
  dimCode : Param n x (dim q)
  height : Param n x t
  unit : Fast n x u
  positive : ∀ i, 0 < u i
  size : ∀ i, (q i).w = 2^t i*u i

namespace DigitTree

variable {A B I J : Type} [Model A] [Model B] {n j t u : I → Nat} {x : I → A}
    {q : I → Digit}

def pull (h : DigitTree n x q t u) (p : J → I) :
    DigitTree (fun z => n (p z)) (fun z => x (p z)) (fun z => q (p z)) (fun z => t (p z))
      (fun z => u (p z)) :=
  ⟨h.dimCode.pull p,h.height.pull p,h.unit.pull p,fun _ => h.positive _,fun _ => h.size _⟩

def attach (h : DigitTree n x q t u) (y : I → B) :
    DigitTree n (fun i => (x i,y i)) q t u :=
  ⟨h.dimCode.attach _,h.height.attach _,h.unit.attach _,h.positive,h.size⟩

def member (h : DigitTree n x q t u) (l : I → List B) :
    DigitTree (fun z : AtList l => n z.1) (fun z => (x z.1,z.2.val)) (fun z => q z.1)
      (fun z => t z.1) (fun z => u z.1) := (h.pull Sigma.fst).attach _

def widthAt (h : DigitTree n x q t u) (hj : Param n x j) :
    Work n x (fun i => span (u i) (t i) (j i)) (fun i => span (u i) (t i) (j i)) := by
  have e : Within n u (fun i => span (u i) (t i) (j i)) :=
    .by_le fun _ => Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  apply ((Wide.Long.cast (h.unit.work _) e).mul (h.height.sub hj).pow2.cast).toNat.change
  intro i; rw [← Int.natCast_mul,Int.toNat_natCast,Nat.mul_comm]; rfl

theorem pos (h : DigitTree n x q t u) (i) : 0 < (q i).w := by
  rw [h.size]
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (h.positive i)

theorem span_pos (h : DigitTree n x q t u) (i j) : 0 < span (u i) (t i) j :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (h.positive i)

theorem conv_pos (h : DigitTree n x q t u) (i j) :
    0 < conversion (q i) (u i) (t i) j :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (h.span_pos ..)

theorem level_cost (h : DigitTree n x q t u) (hj : ∀ i, j i ≤ t i) :
    Within n (fun i => 2^j i * conversion (q i) (u i) (t i) (j i)) (traffic q) := by
  apply Within.by_le
  intro i
  unfold conversion span traffic
  rw [h.size,Nat.mul_left_comm (2^(j i)),← Nat.mul_assoc (2^(j i)),
    Nat.mul_comm (2^(j i)),Nat.pow_sub_mul_pow 2 (hj i)]
  exact Nat.le_refl _

theorem next_cost (h : DigitTree n x q t u) (hj : ∀ i, j i < t i) :
    Within n (fun i => 2^(j i+1) * conversion (q i) (u i) (t i) (j i)) (traffic q) := by
  apply ((h.level_cost (fun i => Nat.le_of_lt (hj i))).factor (.const 2)).mono
  exact fun _ => Nat.le_of_eq (by rw [Nat.pow_succ,Nat.mul_right_comm])

theorem layer_count (h : DigitTree n x q t u) : Within n (fun i => 2^t i) (traffic q) :=
  .by_le fun i => Nat.le_trans
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (h.positive i)) (Nat.le_of_eq (h.size i).symm))
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

end DigitTree
end MSSC.Heavy
