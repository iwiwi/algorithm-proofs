module

public import Convolution.Sums

@[expose] public section
set_option autoImplicit false

/-! Polynomial factors and bit lengths for the machine rules. -/

namespace MSSC
variable {A B I J : Type} [Model A] [Model B] {n a b c d r s : I → Nat}

/-- Polynomial in the two input parameters through their sum. -/
def Poly (n a : I → Nat) := ∃ k : Nat, ∀ i, a i ≤ (n i + 2) ^ k

/-- At most b up to a uniform polynomial and the cost of the empty computation. -/
def Within (n a b : I → Nat) := ∃ k : Nat, ∀ i, a i ≤ (n i + 2) ^ k * (b i + 1)

theorem Poly.reindex (h : Poly n a) (p : J → I) : Poly (n ∘ p) (a ∘ p) := by
  obtain ⟨e,h⟩ := h
  exact ⟨e, fun j => h (p j)⟩

theorem Poly.mono (h : Poly n a) (l : ∀ i, b i ≤ a i) : Poly n b := by
  obtain ⟨e,h⟩ := h
  exact ⟨e, fun i => Nat.le_trans (l i) (h i)⟩

theorem Poly.const (c : Nat) : Poly n (fun _ => c) :=
  ⟨c, fun _ => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) _)⟩

theorem Poly.base (n : I → Nat) : Poly n n := ⟨1, fun _ => by simp⟩

theorem Poly.add (ha : Poly n a) (hb : Poly n b) : Poly n (fun i => a i + b i) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨u+v+1, fun i => ?_⟩
  have h₁ := Nat.le_trans (hu i) (Nat.pow_le_pow_right (by omega) (Nat.le_add_right u v))
  have h₂ := Nat.le_trans (hv i) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left v u))
  rw [Nat.pow_succ]
  exact Nat.le_trans (by omega : a i + b i ≤ (n i + 2)^(u+v) * 2)
    (Nat.mul_le_mul_left _ (by omega))

theorem Poly.mul (ha : Poly n a) (hb : Poly n b) : Poly n (fun i => a i * b i) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  exact ⟨u+v, fun i => by rw [Nat.pow_add]; exact Nat.mul_le_mul (hu i) (hv i)⟩

theorem Poly.pow (ha : Poly n a) (d : Nat) : Poly n (fun i => a i ^ d) := by
  obtain ⟨u, hu⟩ := ha
  exact ⟨u*d, fun i => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (hu i) d⟩

theorem Poly.within (h : Poly n a) (b : I → Nat) : Within n a b := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, fun i => Nat.le_trans (hu i) (by rw [Nat.mul_add, Nat.mul_one]; omega)⟩

theorem Within.by_le (h : ∀ i, a i ≤ b i) : Within n a b :=
  ⟨0, fun i => by simp; exact Nat.le_trans (h i) (Nat.le_succ _)⟩

theorem Within.refl (n a : I → Nat) : Within n a a := by
  exact .by_le fun _ => Nat.le_refl _

theorem Within.ofFactor (p : Poly n c) (h : ∀ i, a i ≤ c i * (b i + 1)) :
    Within n a b := by
  obtain ⟨k,hc⟩ := p
  exact ⟨k, fun i => Nat.le_trans (h i) (Nat.mul_le_mul_right _ (hc i))⟩

theorem Within.add (ha : Within n a c) (hb : Within n b c) :
    Within n (fun i => a i + b i) c := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  apply Within.ofFactor (((Poly.base n).add (.const 2) |>.pow u).add
    ((Poly.base n).add (.const 2) |>.pow v))
  intro i
  rw [Nat.add_mul]
  exact Nat.add_le_add (hu i) (hv i)

theorem Within.plus (ha : Within n a c) (hb : Within n b c) :
    Within n (fun i => a i + b i + 1) c :=
  (ha.add hb).add ((Poly.const 1).within c)

theorem Within.factor (ha : Within n a b) (hc : Poly n c) :
    Within n (fun i => a i * c i) b := by
  obtain ⟨u, hu⟩ := ha
  apply Within.ofFactor (((Poly.base n).add (.const 2) |>.pow u).mul hc)
  intro i
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (hu i)

theorem Within.trans (ha : Within n a b) (hb : Within n b c) : Within n a c := by
  obtain ⟨u, hu⟩ := ha
  have q := (hb.add ((Poly.const 1).within c)).factor (((Poly.base n).add (.const 2)).pow u)
  obtain ⟨w, hw⟩ := q
  exact ⟨w, fun i => Nat.le_trans (hu i) (by rw [Nat.mul_comm]; exact hw i)⟩

theorem Within.poly (ha : Within n a b) (hb : Poly n b) : Poly n a := by
  obtain ⟨u,hu⟩ := ha
  exact ((((Poly.base n).add (.const 2)).pow u).mul (hb.add (.const 1))).mono hu

theorem Within.left (ha : Within n a c) (b : I → Nat) :
    Within n a (fun i => c i + b i) := ha.trans (.by_le fun _ => Nat.le_add_right _ _)

theorem Within.right (ha : Within n a c) (b : I → Nat) :
    Within n a (fun i => b i + c i) := ha.trans (.by_le fun _ => Nat.le_add_left _ _)

/-- A fixed tuple can be encoded as a trie key. -/
@[nospecialize] class Sized (A : Type) [Model A] where
  size : A → Nat
  law : Key size

instance : Sized Bool := ⟨_, .bool⟩
instance : Sized Nat := ⟨_, .nat⟩
instance : Sized Int := ⟨_, .int⟩
instance [Sized A] [Sized B] : Sized (A × B) := ⟨_, .prod Sized.law Sized.law⟩
instance [Sized A] : Sized (List A) := ⟨_, .list Sized.law⟩

/-- The family of records has polynomial bit length. -/
def Small [Sized A] (n : I → Nat) (x : I → A) := Poly n (fun i => Sized.size (x i))

theorem Small.reindex [Sized A] {x : I → A} (h : Small n x) (p : J → I) :
    Small (n ∘ p) (x ∘ p) := Poly.reindex h p

theorem Small.const [Sized A] (x : A) : Small n (fun _ => x) := Poly.const _

theorem Small.pair [Sized A] [Sized B] {x : I → A} {y : I → B}
    (hx : Small n x) (hy : Small n y) : Small n (fun i => (x i, y i)) :=
  ((Poly.add hx hy).add (.const 1))

theorem Small.fst [Sized A] [Sized B] {x : I → A × B}
    (hx : Small n x) : Small n (fun i => (x i).1) :=
  Poly.mono hx fun _ => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)

theorem Small.snd [Sized A] [Sized B] {x : I → A × B}
    (hx : Small n x) : Small n (fun i => (x i).2) :=
  Poly.mono hx fun _ => Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)

theorem Poly.small (p : Poly n a) : Small n a :=
  (p.add (.const 2)).mono fun _ => Nat.add_le_add_right (Nat.log2_le_self _) _

theorem Small.bits_nat (h : Small n a) : Poly n (bits ∘ a) := h

theorem bits_mono {a b : Nat} (h : a ≤ b) : bits a ≤ bits b :=
  by
    by_cases h₀ : a = 0
    · subst a; simp [bits]
    apply Nat.add_le_add_right
    have e := Nat.lt_of_le_of_lt h (Nat.lt_log2_self (n := b))
    exact Nat.le_of_lt_succ ((Nat.log2_lt h₀).mpr e)

theorem Small.le (h : Small n a) (l : ∀ i, b i ≤ a i) : Small n b :=
  h.bits_nat.mono fun i => bits_mono (l i)

theorem Small.pow2 (p : Poly n b) : Small n (fun i => 2^b i) := by
  apply (p.add (.const 2)).mono
  intro i
  change (2^b i).log2 + 2 ≤ b i + 2
  simp

theorem bits_pow_bound (a : Nat) : a ≤ 2^bits a := by
  have h := Nat.lt_log2_self (n := a)
  exact Nat.le_trans (Nat.le_of_lt h) (Nat.pow_le_pow_right (by omega) (by unfold bits; omega))

theorem Small.add (ha : Small n a) (hb : Small n b) : Small n (fun i => a i + b i) := by
  apply (Small.pow2 ((ha.bits_nat.add hb.bits_nat).add (.const 1))).le
  intro i
  have h₁ := Nat.le_trans (bits_pow_bound (a i))
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ (bits (b i))))
  have h₂ := Nat.le_trans (bits_pow_bound (b i))
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ (bits (a i))))
  rw [Nat.pow_succ]; simp only [Function.comp_apply]; omega

theorem Small.mul (ha : Small n a) (hb : Small n b) : Small n (fun i => a i * b i) := by
  apply (Small.pow2 (ha.bits_nat.add hb.bits_nat)).le
  intro i
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (bits_pow_bound _) (bits_pow_bound _)

theorem Small.pow (ha : Small n a) (hb : Poly n b) : Small n (fun i => a i ^ b i) := by
  apply (Small.pow2 (ha.bits_nat.mul hb)).le
  intro i
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (bits_pow_bound _) _

theorem Small.abs {x : I → Int} (h : Small n x) : Small n (fun i => (x i).natAbs) := h
theorem Small.int {x : I → Int} (h : Small n (fun i => (x i).natAbs)) : Small n x := h

theorem Small.cast (h : Small n a) : Small n (fun i => (a i : Int)) := by
  apply Small.int
  simpa only [Int.natAbs_natCast] using h

theorem Small.toNat {x : I → Int} (h : Small n x) : Small n (fun i => (x i).toNat) :=
  h.abs.le (fun i => by omega)

variable {x y : I → Int}

theorem Small.iadd (h : Small n x) (g : Small n y) : Small n (fun i => x i + y i) :=
  Small.int ((h.abs.add g.abs).le fun _ => Int.natAbs_add_le _ _)

theorem Small.isub (h : Small n x) (g : Small n y) : Small n (fun i => x i - y i) :=
  Small.int ((h.abs.add g.abs).le fun _ => Int.natAbs_sub_le _ _)

theorem Small.imul (h : Small n x) (g : Small n y) : Small n (fun i => x i * y i) :=
  Small.int ((h.abs.mul g.abs).le fun _ => by simp [Int.natAbs_mul])

theorem Small.idiv (h : Small n x) (y : I → Int) : Small n (fun i => x i / y i) := by
  apply Small.int
  exact h.abs.le fun i => Int.natAbs_ediv_le_natAbs _ _

theorem Small.imod (hy : Small n y) (x : I → Int) (pos : ∀ i, 0 < y i) :
    Small n (fun i => x i % y i) := by
  apply Small.int
  apply hy.abs.le
  intro i
  have h₁ := Int.emod_nonneg (x i) (Int.ne_of_gt (pos i))
  have h₂ := Int.emod_lt_of_pos (x i) (pos i)
  omega

abbrev AtList {I A : Type} (xs : I → List A) := (i : I) × {u // u ∈ xs i}

theorem Small.list [Sized A] {xs : I → List A} (hl : Poly n (fun i => (xs i).length))
    (he : Small (fun p : AtList xs => n p.1) (fun p => p.2.val)) : Small n xs := by
  obtain ⟨d, hd⟩ := he
  apply ((hl.mul ((((Poly.base n).add (.const 2)).pow d).add (.const 1))).add (.const 1)).mono
  intro i
  exact Nat.add_le_add_right (mass_bound fun a ha =>
    Nat.add_le_add_right (hd ⟨i, a, ha⟩) _) _

theorem Small.length [Sized A] {xs : I → List A} (hx : Small n xs) :
    Poly n (fun i => (xs i).length) := by
  apply Poly.mono hx
  intro i
  have h : mass (xs i) (fun _ => 1) ≤ mass (xs i) (fun z => Sized.size z + 1) :=
    mass_le fun _ _ => by omega
  rw [mass_const, Nat.mul_one] at h
  exact Nat.le_trans h (Nat.le_succ _)

theorem Small.members [Sized A] {xs : I → List A} (hx : Small n xs)
    {z : I → A} (hm : ∀ i, z i ∈ xs i) : Small n z := by
  apply Poly.mono hx
  intro i
  have h := mass_mem_le (hm i) (fun z => Sized.size z + 1)
  exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans h (Nat.le_succ _))

theorem Small.bools {xs : I → List Bool} (h : Poly n (fun i => (xs i).length)) : Small n xs :=
  Small.list h (Poly.const 1)

end MSSC
