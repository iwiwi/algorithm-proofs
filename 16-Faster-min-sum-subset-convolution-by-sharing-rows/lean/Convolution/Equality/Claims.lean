module

public import Convolution.Equality.Sieve

@[expose] public section
set_option autoImplicit false

/-!
Recover and cache certified cell counts. At most 2n+1 batches suffice,
since the initial number of cells is bounded by 4^n.
-/

namespace MSSC
namespace Chart

def claim (q : Chart) (l : List Nat) (z : Cell) :=
  if q.certificate l.prod z = 0 then [(z,q.moment l.prod 0 0 z)] else []
def claims (q : Chart) (k : Nat) (l : List Nat) := (q.domain k).flatMap (q.claim l)
def responses (q : Chart) (k : Nat) (v : List (List Nat)) := v.flatMap (q.claims k)
def cache (q : Chart) (k : Nat) (v : List (List Nat)) := group (q.responses k v)
def pending (q : Chart) (k : Nat) (v : List (List Nat)) :=
  (q.domain k).filter fun z => (q.cache k v z).isEmpty
def history (q : Chart) (k : Nat) : Nat → List (List Nat)
  | 0 => []
  | i+1 =>
    let v := q.history k i
    q.filters k (q.pending k v) steps :: v
def rounds (q : Chart) := 2*q.n+1

def valid (q : Chart) (k : Nat) (v : List (List Nat)) :=
  ∀ l ∈ v, q.legal k l ∧ l.length ≤ steps

variable {q : Chart} {k : Nat} {a : List Nat} {z : Cell} {v : List (List Nat)} {c : Int}

theorem claim_iff :
    (z,c) ∈ q.claims k a ↔ z ∈ q.domain k ∧ q.certificate a.prod z = 0 ∧ c = q.count z := by
  constructor
  · intro h
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
    unfold claim at h
    split at h
    · rename_i he
      simp only [List.mem_singleton,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨hu,he,count_of_certificate he⟩
    · contradiction
  · rintro ⟨hz,he,rfl⟩
    refine List.mem_flatMap.mpr ⟨z,hz,?_⟩
    simp [claim,he,count_of_certificate he]

theorem cache_iff : c ∈ q.cache k v z ↔
    z ∈ q.domain k ∧ c = q.count z ∧ ∃ a ∈ v, q.certificate a.prod z = 0 := by
  rw [cache,group_mem,responses,List.mem_flatMap]
  simp only [claim_iff]
  grind

theorem empty_iff (hz : z ∈ q.domain k) (v : List (List Nat)) :
    (q.cache k v z).isEmpty ↔ ∀ a ∈ v, q.certificate a.prod z ≠ 0 := by
  constructor
  · intro h a ha e
    have he := (cache_iff (v := v) (c := q.count z)).mpr ⟨hz,rfl,a,ha,e⟩
    rw [List.isEmpty_iff.mp h] at he
    contradiction
  · intro h
    apply List.isEmpty_iff.mpr
    cases e : q.cache k v z with
    | nil => rfl
    | cons y l =>
      have he : y ∈ q.cache k v z := by rw [e]; simp
      obtain ⟨_,_,a,ha,h₁⟩ := cache_iff.mp he
      exact False.elim (h a ha h₁)

theorem cached (h : (q.cache k v z).isEmpty = false) :
    (q.cache k v z).headD 0 = q.count z := by
  apply ((cache_iff (v := v) (k := k)).mp ?_).2.1
  cases e : q.cache k v z with
  | nil => simp [e] at h
  | cons y l => simp [List.headD]

theorem pending_sub (q : Chart) (k : Nat) (v : List (List Nat)) :
    q.pending k v ⊆ q.domain k :=
  List.filter_sublist.subset

theorem pending_cons (q : Chart) (k : Nat) (a : List Nat) (v : List (List Nat)) :
    q.pending k (a::v) =
    (q.pending k v).filter fun z => decide (q.certificate a.prod z ≠ 0) := by
  rw [pending,pending,List.filter_filter]
  apply List.filter_congr
  intro z hz
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,empty_iff hz,List.forall_mem_cons,decide_eq_true_eq]

theorem history_valid (q : Chart) (hk : k = q.plan.k) (i : Nat) :
    q.valid k (q.history k i) := by
  induction i with
  | zero => simp [valid,history]
  | succ i ih =>
    rw [history]
    exact List.forall_mem_cons.mpr ⟨⟨q.filters_legal hk _ _,by simp⟩,ih⟩

theorem history_length (q : Chart) (k i : Nat) :
    (q.history k i).length = i := by induction i <;> simp [history, *]

theorem pending_bound (hq : q.bounded) (hk : k = q.plan.k) (i : Nat) :
    2^i * (q.pending k (q.history k i)).length ≤ (q.domain k).length := by
  induction i with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact List.length_filter_le ..
  | succ i ih =>
    simp only [history,pending_cons,Nat.pow_succ]
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _
      (half hq hk (q.pending_sub k (q.history k i)))) ih

theorem smaller (q : Chart) (k : Nat) : (q.domain k).length < 2^q.rounds := by
  apply Nat.lt_of_le_of_lt (Nat.le_trans (List.length_filter_le ..) (cells_le ..))
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3 ≤ 4) _)
    (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _))
  rw [← Nat.pow_add,SplitPlan.dim,show 4 = 2^2 by decide,← Nat.pow_mul,rounds]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem covered (hq : q.bounded) (hk : k = q.plan.k) :
    q.pending k (q.history k q.rounds) = [] := by
  have h := Nat.lt_of_le_of_lt (pending_bound hq hk q.rounds) (q.smaller k)
  apply List.length_eq_zero_iff.mp
  apply Nat.eq_zero_of_not_pos
  exact fun hp => Nat.not_le_of_gt h (Nat.le_mul_of_pos_right _ hp)

theorem recovered (hq : q.bounded) (hk : k = q.plan.k) (hz : z ∈ q.domain k) :
    (q.cache k (q.history k q.rounds) z).headD 0 = q.count z := by
  apply cached
  cases e : (q.cache k (q.history k q.rounds) z).isEmpty with
  | false => rfl
  | true =>
    have h : z ∈ q.pending k (q.history k q.rounds) := List.mem_filter.mpr ⟨hz,e⟩
    rw [covered hq hk] at h
    contradiction

end Chart
end MSSC
