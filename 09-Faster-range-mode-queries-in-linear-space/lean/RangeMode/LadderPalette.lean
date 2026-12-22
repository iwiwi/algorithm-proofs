module

public import RangeMode.LadderFirst
public import RangeMode.JumpIndex

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

/-- A common palette is sorted once by global count. Every layer
can restrict to a prefix of it. -/
def order (A : List Nat) :=
  (heavy A 0 A).mergeSort (fun x y => decide (A.count y ≤ A.count x))

theorem ordered (A : List Nat) : (order A).Pairwise (fun x y => A.count y ≤ A.count x) := by
  have ht : ∀ a b c : Nat, decide (A.count b ≤ A.count a) →
      decide (A.count c ≤ A.count b) → decide (A.count c ≤ A.count a) := by
    simp only [decide_eq_true_eq]; intro a b c h₁ h₂; omega
  have hv : ∀ a b : Nat, decide (A.count b ≤ A.count a) || decide (A.count a ≤ A.count b) := by
    simp only [Bool.or_eq_true,decide_eq_true_eq]; intro a b; omega
  simpa [order] using List.pairwise_mergeSort (le := fun a b => decide (A.count b ≤ A.count a))
    ht hv (heavy A 0 A)

theorem unique (A : List Nat) : (order A).Nodup :=
  (List.mergeSort_perm ..).symm.nodup (heavy_spec _ _ _).1

theorem first_slots {A : List Nat} {x f U : Nat} (hf : f ≤ A.count x) (hh : A.length < U*f) :
    ∃ k < U, (order A)[k]? = some x := by
  have hx : x ∈ A := List.count_pos_iff.mp
    (Nat.lt_of_lt_of_le (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hh)) hf)
  have he : x ∈ order A := by
    rw [order,List.mem_mergeSort]
    exact ((heavy_spec _ _ _).2 x).mpr ⟨hx,List.count_pos_iff.mpr hx⟩
  obtain ⟨k,hk,hv⟩ := List.mem_iff_getElem.mp he
  refine ⟨k,?_,by rw [List.getElem?_eq_getElem hk,hv]⟩
  apply Nat.lt_of_not_ge; intro hl
  let xs := (order A).take U
  have hu : xs.length = U := (List.length_take).trans (Nat.min_eq_left (by omega))
  have hr : U*f ≤ total U (Packed.entry xs A) := by
    rw [← total_const]
    apply total_le
    intro i hi
    have h₁ : i < (order A).length := by omega
    have h₂ := List.pairwise_iff_getElem.mp (ordered A) i k h₁ hk (by omega)
    rw [hv] at h₂
    dsimp only [Packed.entry,xs]
    rw [List.getElem?_take_of_lt hi,List.getElem?_eq_getElem h₁]
    exact Nat.le_trans hf h₂
  rw [Packed.entries _ (Nat.le_of_eq hu)] at hr
  exact Nat.not_le_of_gt hh (Nat.le_trans hr
    (mass_upper _ _ ((unique A).sublist (List.take_sublist ..))))

structure Base where
  b : Frame
  B : Nat
  d : Nat
  bp : 0 < B
  dp : 0 < d
  dq : d ≤ b.Q
  maxN : b.Q*B ≤ 2^b.p.l
  wide : 2*b.M ≤ b.R

namespace Base

def keys (p : Base) (A : List Nat) := (order A).take p.d
def key (p : Base) (A : List Nat) : Keys := fun k => ((p.keys A)[k]?).getD 0
def matrix (p : Base) (A : List Nat) : Prefixes :=
  fun k i => Packed.entry (p.keys A) (A.take (i*p.B)) k

theorem keys_len (p : Base) (A : List Nat) : (p.keys A).length ≤ p.d := by
  rw [keys,List.length_take]; exact Nat.min_le_left _ _

theorem mass_bound (p : Base) (A xs : List Nat) :
    total p.d (Packed.entry (p.keys A) xs) ≤ xs.length := by
  rw [Packed.entries _ (p.keys_len A)]
  exact mass_upper _ _ ((unique A).sublist (List.take_sublist ..))

theorem actual (p : Base) (A : List Nat) {i j : Nat} (h : i ≤ j) (k : Nat) :
    score (p.matrix A) i j k = Packed.entry (p.keys A) (slice A (i*p.B) (j*p.B)) k := by
  rw [score,matrix,matrix,entry_diff _ A _ (Nat.mul_le_mul_right p.B h),Nat.add_sub_cancel_left]

theorem fits (p : Base) (A : List Nat) {i j : Nat} (h : i ≤ j) (k : Nat) :
    score (p.matrix A) i j k ≤ mass A p.B i j (p.key A k) := by
  rw [p.actual A h]
  unfold Packed.entry key
  cases (p.keys A)[k]? <;> simp [mass,freq]

theorem covers {p : Base} {A : List Nat} {i j x U : Nat}
    (h : i ≤ j) (hu : U ≤ p.d) (hbig : A.length < U*mass A p.B i j x) :
    ∃ k < U, (∀ a b, a ≤ b → score (p.matrix A) a b k = mass A p.B a b x) ∧
      score (p.matrix A) i j k = mass A p.B i j x := by
  obtain ⟨k,hk,hv⟩ := first_slots (slice_count_bound _ _ x) hbig
  have he (a b : Nat) (he : a ≤ b) : score (p.matrix A) a b k = mass A p.B a b x := by
    rw [p.actual A he,Packed.entry,keys,List.getElem?_take_of_lt (Nat.lt_of_lt_of_le hk hu),hv]
    rfl
  exact ⟨k,hk,he,he i j h⟩

end Base

end RangeMode.Ladder
