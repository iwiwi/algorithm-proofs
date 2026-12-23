module

public import Convolution.Fixed.Choice

@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 70000

/-!
The simultaneous probe cost. The code controls all side-list lengths and
the number of fixed rows. Only the number of moving matches requires the
phase selection. The two independent searches will be charged separately.
-/

namespace MSSC
namespace Frame

variable {a : Frame} {l : List Nat}

theorem layout (hk : a.k = a.q.plan.k) : a.e ≤ a.q.plan.k :=
  Nat.le_trans a.nominal (Nat.le_of_eq hk)

theorem suffix_ok (hk : a.k = a.q.plan.k) : a.k ≤ a.d :=
  Nat.le_trans (Nat.le_of_eq hk) a.q.plan.k_d

theorem dense_bound (a : Frame) (hk : a.k = a.q.plan.k) (L : Nat) (W : Weights) (j b : Nat)
    (off : Int) :
    (a.probe L W j b off).denseBill a.code ≤
      (1+(a.m+2)*2^a.w)*SplitPlan.budget a.q.plan := by
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add a.q.plan.front_le (Nat.le_trans
    (a.q.plan.product (layout hk) a.w) (Nat.le_of_eq (by ac_rfl)))

theorem address_count (a : Frame) (hk : a.k = a.q.plan.k) :
    (others a.t).length * 2^a.d ≤ SplitPlan.budget a.q.plan := by
  have ht : a.t ≤ a.q.plan.k := Nat.le_trans (Nat.sub_le ..) (layout hk)
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (others_le _)
    (Nat.pow_le_pow_right (by decide) ht))) a.q.plan.square

theorem pairs_count (a : Frame) (hk : a.k = a.q.plan.k) :
    (others a.t).length * (parts a.d a.k).length ≤ SplitPlan.budget a.q.plan := by
  rw [hk]
  exact a.q.plan.parts_cost (layout hk)

theorem ledger_bound (hk : a.k = a.q.plan.k) (hi : a.i ≤ steps) (hl : a.q.legal a.k l)
    (he : l.length = a.i) (j b : Nat) {off : Int} (hf : off = 0 ∨ off = -(l.prod:Int)) :
    (a.probe l.prod (a.weigh l) j b off).ledgerBill a.code ≤
      (5+3*(a.m+1)+(a.m+1)*a.m^a.i)*SplitPlan.budget a.q.plan := by
  let B := SplitPlan.budget a.q.plan
  let J := a.probe l.prod (a.weigh l) j b off
  have hw : a.amplitude l.prod (a.weigh l) :=
    ⟨room hi hl (Nat.le_of_eq he),weigh_length ..⟩
  have hs : 2^a.t ≤ B := a.q.plan.small (layout hk)
  have ha := a.address_count hk
  have hb := a.pairs_count hk
  have ht : a.t ≤ a.d := Nat.le_trans (Nat.sub_le ..) (Nat.le_trans a.nominal (suffix_ok hk))
  have hf' : (others a.t).length * (2*3^a.m) ≤ 2*B := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (others_le _)
      (Nat.pow_le_pow_right (by decide) ht)))
    apply Nat.le_trans _ (Nat.mul_le_mul_left 2 a.q.plan.front_le)
    exact Nat.le_of_eq (by unfold front m d; ac_rfl)
  have hl' : mass (others a.t) (fun v => (shortlist (a.D v) a.q.plan.A a.q.plan.B).length *
      a.suffixes.length) ≤ (a.m+1)*B := by
    rw [suffixes,hk]
    exact a.q.plan.left_lists a.compressed
  have hr' : mass (others a.t) (fun v => rightMass (a.D v) * 2^a.d) ≤ (a.m+1)*B := by
    rw [mass_mul_right]
    exact a.q.plan.right_lists a.compressed
  have hd : mass (others a.t) (fun v => J.matchesCost (a.D v)) ≤
      ((a.m+1)*a.m^a.i) * B + (a.m+1)*B := Nat.le_trans (single_cost hw j b hf)
    (Nat.add_le_add (weigh_bound hk hi hl he) (Nat.le_trans (a.stationary_le _)
      (by rw [suffixes,hk]; exact a.q.plan.fixed_lists (layout hk))))
  change 2^a.t + mass (others a.t) (fun v => J.debitBill (a.D v)) ≤ (5+3*(a.m+1)+(a.m+1)*a.m^a.i)*B
  simp only [Probe.debitBill,Probe.setup,Probe.size_eq,a.dim,mass_add,mass_const]
  change 2^a.t + ((others a.t).length * (2*3^a.m) + (others a.t).length * 2^a.d +
    (others a.t).length * (parts a.d a.k).length +
    (mass (others a.t) (fun v => (shortlist (a.D v) a.q.plan.A a.q.plan.B).length * a.suffixes.length) +
      mass (others a.t) (fun v => rightMass (a.D v) * 2^a.d)) +
    mass (others a.t) (fun v => J.matchesCost (a.D v))) ≤ _
  rw [Nat.add_mul,Nat.add_mul 5,Nat.mul_assoc 3]
  unfold B at *
  omega

theorem bill_bound (hk : a.k = a.q.plan.k) (hi : a.i ≤ steps) (hl : a.q.legal a.k l)
    (he : l.length = a.i) (j b : Nat) {off : Int} (hf : off = 0 ∨ off = -(l.prod:Int)) :
    (a.probe l.prod (a.weigh l) j b off).bill a.code ≤
      ((1+(a.m+2)*2^a.w)+(5+3*(a.m+1)+(a.m+1)*a.m^a.i))*SplitPlan.budget a.q.plan := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (a.dense_bound hk ..) (ledger_bound hk hi hl he j b hf)

end Frame

variable {I : Type} {n k N i b : I → Nat} {q : I → Chart}

theorem Poly.bounded_pow (h : Poly n N) {c : Nat} (hi : ∀ z, i z ≤ c) :
    Poly n (fun z => N z ^ i z) := by
  apply ((h.add (.const 1)).pow c).mono
  intro z
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (hi z))

theorem Poly.extra (h : Poly n N) : Poly n (fun z => 2^extraBits (N z)) := by
  apply ((Poly.const (2^20)).mul (((h.add (.const 2)).mul (.const 4)).pow 4)).mono
  intro z
  rw [extraBits,Nat.pow_add,Nat.mul_comm 4 (bits _),Nat.pow_mul,bits,Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    (Nat.log2_self_le (by omega))) _)

theorem Poly.wide (h : Poly n N) (hi : ∀ z, i z ≤ steps) :
    Poly n (fun z => 2^(extraBits (N z) * i z + 1)) := by
  simp only [Nat.pow_succ,Nat.pow_mul]
  exact (h.extra.bounded_pow hi).mul (.const 2)

theorem Chart.limit_eq (q : Chart) (k : Nat) :
    q.limit k = factor (q.cap k) * 2^extraBits q.bound := Nat.pow_add ..

theorem middle_within (h : Poly n (fun z => (q z).bound)) (hk : ∀ z, k z = (q z).plan.k) :
    Within n (fun z => (q z).limit (k z) * SplitPlan.budget (q z).plan)
      (fun z => SplitPlan.middle (q z).plan) := by
  apply ((Within.refl _ _).factor h.extra).mono
  intro z
  rw [Chart.limit_eq,SplitPlan.middle,(q z).cap_eq (hk z)]
  exact Nat.le_of_eq (by ac_rfl)

theorem search_within (h : Poly n (fun z => (q z).bound))
    (hk : ∀ z, k z = (q z).plan.k) :
    Within n (fun z => (q z).limit (k z) * SplitPlan.middle (q z).plan)
      (fun z => SplitPlan.chartRate (q z).plan) := by
  apply ((Within.refl _ _).factor h.extra).mono
  intro z
  rw [Chart.limit_eq,SplitPlan.chartRate,(q z).cap_eq (hk z)]
  exact Nat.le_of_eq (by ac_rfl)

theorem primes_within (h : Poly n (fun z => (q z).bound))
    (hk : ∀ z, k z = (q z).plan.k) :
    Within n (fun z => (q z).limit (k z) * (q z).limit (k z))
      (fun z => SplitPlan.chartRate (q z).plan) := by
  apply ((search_within h hk).factor h.extra).mono
  intro z
  rw [Nat.mul_assoc,Chart.limit_eq,SplitPlan.middle,(q z).cap_eq (hk z)]
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (SplitPlan.base_pos _))

end MSSC
