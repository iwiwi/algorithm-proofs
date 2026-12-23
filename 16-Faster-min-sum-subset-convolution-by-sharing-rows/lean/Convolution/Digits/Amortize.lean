module

public import Convolution.Digits.Reverse

@[expose] public section
set_option autoImplicit false

/-! Leaves with the same active rows still pay the volume of those
rows each time. In contrast, the extra charge for eliminating an item
occurs at most once in the entire leaf pass. -/

namespace MSSC.Heavy

def Digit.prices (q : Digit) (r : Rows) (t i : Nat) :=
  price (q.node t i) (q.before r t i)

theorem price_bound {q : Digit} {r : Rows} {t : Nat}
    (h : q.w=2^t*stride q.n) (ht : lanes q.n ≤ 2^t)
    (hv : volume q.n r ≤ 3^q.n) :
    mass (List.range (2^t)) (q.prices r t) ≤ (1+2*3^9)*budget q := by
  have e (i) : (q.node t i).w = stride q.n := by
    simpa using Digit.node_width h (Nat.le_refl t) i
  have w : 2^t*3^q.n ≤ 3^9*budget q := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (all_le q.n))
    unfold budget
    rw [h]
    exact Nat.le_of_eq (by ac_rfl)
  have hd := q.spent r t (2^t)
  have he : mass (List.range (2^t)) (q.lost r t) * lanes q.n ≤ 3^9*budget q := by
    apply Nat.le_trans _ w
    rw [Nat.mul_comm (2^t)]
    exact Nat.mul_le_mul (Nat.le_trans (by omega) hv) ht
  have ha : mass (List.range (2^t)) (fun i => volume q.n (q.before r t i)) ≤ 3^9*budget q := by
    have v := mass_bound (xs:=List.range (2^t)) (f:=fun i => volume q.n (q.before r t i))
      (fun i _ => Nat.le_trans (q.balance r t i) hv)
    rw [List.length_range] at v
    exact Nat.le_trans v w
  unfold Digit.lost at he
  unfold Digit.prices
  simp only [price,budget,e,Digit.node_dim,mass_add,mass_mul_right,mass_const,
    List.length_range,← h]
  unfold budget at he ha
  omega

structure Tree {I A : Type} [Model A] (n : I → Nat) (x : I → A)
    (q : I → Digit) (t : I → Nat) where
  dimCode : Param n x (dim q)
  height : Param n x t
  size : ∀ i, (q i).w = 2^t i*stride (q i).n

namespace Tree
variable {A I : Type} [Model A] {n t : I → Nat} {x : I → A}
    {q : I → Digit} {r : I → Rows}

def pull {J : Type} (h : Tree n x q t) (p : J → I) :
    Tree (fun z => n (p z)) (fun z => x (p z)) (fun z => q (p z)) (fun z => t (p z)) :=
  ⟨h.dimCode.pull p,h.height.pull p,fun _ => h.size _⟩

def attach {B : Type} [Model B] (h : Tree n x q t) (y : I → B) : Tree n (fun i => (x i,y i)) q t :=
  ⟨h.dimCode.attach _,h.height.attach _,h.size⟩

def unit (h : Tree n x q t) : Known n x (fun i => stride (q i).n) :=
  let a := (h.dimCode.div 9).pow2
  a.mul a

def length (h : Tree n x q t) : Known n x (width q) :=
  (h.height.pow2.mul h.unit).change fun _ => (h.size _).symm

def geometry (h : Tree n x q t) : DigitTree n x q t (fun i => stride (q i).n) :=
  ⟨h.dimCode,h.height,h.unit.fast,fun _ => stride_pos _,h.size⟩

theorem fits (_h : Tree n x q t) : Within n (traffic q) (base q) :=
  .by_le fun i => by
    unfold traffic base budget
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (cube_peak _)

theorem pos (h : Tree n x q t) (i) : 0 < (q i).w := h.geometry.pos i

def leaves (h : Tree n x q t) (hg : Fast n x (fun i => (q i).data)) :
    Work n x (fun i => (q i).nodes (t i)) (base q) :=
  (h.geometry.leaves hg).budget h.fits

theorem leaf_width (h : Tree n x q t) (i a) :
    ((q i).node (t i) a).w = stride ((q i).node (t i) a).n := by
  rw [Digit.node_dim]
  simpa using Digit.node_width (h.size i) (Nat.le_refl (t i)) a

theorem leaf_cost (h : Tree n x q t) (ht : ∀ i, lanes (q i).n ≤ 2^t i)
    (hv : ∀ i, volume (q i).n (r i) ≤ 3^(q i).n) :
    Within n (fun i => mass (List.range (2^t i)) (fun j =>
        (q i).prices (r i) (t i) j + bits j)) (base q) := by
  have c := (h.geometry.layer_count.trans h.fits).factor h.height.pow2.small.bits_nat
  apply (((Within.refl _ _).factor (.const (1+2*3^9))).add c).mono
  intro i
  rw [mass_add]
  apply Nat.add_le_add
  · rw [Nat.mul_comm]; exact price_bound (h.size i) (ht i) (hv i)
  · have e := mass_bound (xs:=List.range (2^t i)) (f:=bits)
      (fun _ hj => bits_mono (Nat.le_of_lt (List.mem_range.mp hj)))
    rwa [List.length_range] at e

end Tree
end MSSC.Heavy
