module

public import Convolution.Heavy.Histogram

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Access to digit tables. The per-mask and per-prime conversions
share a single work bound w times the peak rate. -/

namespace MSSC.Heavy

open Wide

def budget (q : Digit) := q.w*peakRate q.n

abbrev dim {I : Type} (q : I → Digit) := fun i => (q i).n
abbrev width {I : Type} (q : I → Digit) := fun i => (q i).w
abbrev speed {I : Type} (q : I → Digit) := fun i => pace (q i).n
abbrev space {I : Type} (q : I → Digit) := fun i => peakRate (q i).n
abbrev base {I : Type} (q : I → Digit) := fun i => budget (q i)
abbrev poolOf {I : Type} (q : I → Digit) := fun i => keys (q i).w

structure Given {I A : Type} [Model A] (n : I → Nat) (x : I → A) (q : I → Digit) where
  get : Fast n x (fun i => (q i).data)
  poly : Poly n (dim q)
  wide : ∀ i, (q i).w = stride (q i).n

namespace Given
variable {A B I J : Type} [Model A] [Model B] {n : I → Nat} {x : I → A} {q : I → Digit}

def pull (h : Given n x q) (f : J → I) :
    Given (fun j => n (f j)) (fun j => x (f j)) (fun j => q (f j)) :=
  ⟨h.get.pull f,h.poly.reindex f,fun _ => h.wide _⟩

def attach (h : Given n x q) (a : I → B) : Given n (fun i => (x i,a i)) q :=
  ⟨h.get.attach a,h.poly,h.wide⟩

def member (h : Given n x q) (l : I → List B) :
    Given (fun p : AtList l => n p.1) (fun p => (x p.1,p.2.val)) (fun p => q p.1) :=
  (h.pull Sigma.fst).attach _

def dimension (h : Given n x q) : Param n x (dim q) := ⟨h.get.fst,h.poly⟩

def lanesCode (h : Given n x q) : Known n x (fun i => lanes (q i).n) :=
  (h.dimension.div 9).pow2

def wid (h : Given n x q) : Known n x (width q) :=
  (h.lanesCode.mul h.lanesCode).change fun _ => (h.wide _).symm

theorem pos (h : Given n x q) (i) : 0 < (q i).w := by rw [h.wide]; exact stride_pos _

theorem shelf (h : Given n x q) : Shelf n (dim q) (width q) := by
  refine ⟨h.poly,h.wid.small,h.pos,.by_le ?_,.by_le ?_⟩
  · intro i; simp only [dim,width,h.wide]; exact stride_shelf _
  · intro i; simp only [dim,width,h.wide,Nat.pow_two]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (stride_short _)) (stride_shelf _)

def num (h : Given n x q) : Known n x (fun i => size (q i).w) :=
  (Known.nat _ 64).mul (h.wid.add (.nat _ 5))

theorem topCost (h : Given n x q) : Within n (fun i => Wide.top (size (q i).w)) (width q) :=
  top_bill h.num.small (((Within.refl n (width q)).add ((Poly.const 5).within _)).factor
    (.const 64) |>.mono fun _ => Nat.le_of_eq (Nat.mul_comm ..))

theorem count (h : Given n x q) : Within n (fun i => (poolOf q i).length) (width q) :=
  h.topCost.mono fun _ => Wide.pool_le _

theorem short (h : Given n x q) : ShortRows n (poolOf q) :=
  (ShortRows.range (known_top h.num).small).filter (fun _ => primeTest)

def pool (h : Given n x q) : Batch n x (poolOf q) (base q) := by
  apply ((known_top h.num).primes (fun _ => Wide.top_pos _)).grow
  simp only [← Nat.pow_two]
  exact (h.topCost.squared h.pos).trans (h.shelf.fits.trans h.shelf.once)

theorem baseSmall (h : Given n x q) : Small n (base q) :=
  h.wid.small.mul (peak_small h.poly)

theorem light (h : Given n x q) : Within n (fun i => 2^(q i).n*(q i).w^2) (base q) := by
  have t := h.shelf.pay.product (Within.refl n (width q)) (fun _ => peak_positive _) h.pos
  apply (Within.trans _ (t.trans (.by_le fun _ => Nat.le_of_eq (Nat.mul_comm ..))))
  apply Within.by_le
  intro i
  rw [Nat.pow_two,← Nat.mul_assoc]
  exact Nat.le_refl _

end Given
end MSSC.Heavy
