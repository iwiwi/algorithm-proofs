module

public import Convolution.Equality.Certificate

@[expose] public section
set_option autoImplicit false

/-!
## Choosing a deterministic divisibility filter

The sum of modular counts contains a constant true part. Every false
term is eliminated by all but at most b+2 primes at each step, even when
the previous modulus already contains some of the primes.
-/

namespace MSSC
variable {A : Type}

theorem length_by_hits (u : List A) (p : A → Bool) :
    (u.filter p).length = mass u (fun z => hit (p z)) := by
  induction u with
  | nil => rfl
  | cons z u ih => cases e : p z <;> simp [e,ih,hit,Nat.add_comm]

theorem length_by_decide (u : List A) (p : A → Prop) [DecidablePred p] :
    (u.filter fun z => decide (p z)).length = mass u (fun z => hit (p z)) := by
  rw [length_by_hits]
  exact mass_congr fun z _ => by simp [hit]

namespace Chart
variable {q : Chart} {k L p : Nat} {z : Cell} {u : Pair}

theorem pool_card (q : Chart) (hk : k = q.plan.k) :
    (q.bound+2) * (4*factor q.plan.capacity) ≤ (q.primesFor k).length := by
  rw [primesFor,q.cap_eq hk]
  exact pool_size _ _ (Nat.le_trans (span_le _) (Nat.le_trans q.plan.capacity_le
    (Nat.le_trans (Nat.le_trans q.plan.k_d q.plan.d_le) (Nat.le_add_right _ _))))

theorem pool_pos (q : Chart) (hk : k = q.plan.k) : 0 < (q.primesFor k).length :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (Nat.mul_pos (by decide) (factor_pos _)))
    (q.pool_card hk)

theorem pool_le (q : Chart) (k : Nat) : (q.primesFor k).length ≤ q.limit k :=
  Nat.le_trans (List.length_filter_le ..)
    (Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range))

theorem test_parent (h : q.test (p*L) z u) : q.test L z u ∧ q.test p z u := by
  unfold test at *
  rw [Int.natCast_mul] at h
  exact ⟨Int.dvd_trans (Int.dvd_mul_left ..) h,Int.dvd_trans (Int.dvd_mul_right ..) h⟩

theorem prime_hits (hq : q.bounded) (k L : Nat) (z : Cell) (u : Pair) :
    mass (q.primesFor k) (fun p => hit (q.falseHit (p*L) z u)) ≤
      (q.bound+2) * hit (q.falseHit L z u) := by
  by_cases he : q.falseHit L z u
  · rw [hit_yes he,Nat.mul_one,← length_by_decide]
    let v := (q.primesFor k).filter fun p => decide (q.falseHit (p*L) z u)
    have hv (p : Nat) (hp : p ∈ v) : Prime p ∧ p ∣ (q.residual z u).natAbs := by
      obtain ⟨h,e⟩ := List.mem_filter.mp hp
      have g : q.falseHit (p*L) z u := of_decide_eq_true e
      have hd := Int.natAbs_dvd_natAbs.mpr (test_parent g.1).2
      exact ⟨(prime_limits h).1,hd⟩
    have hp : 0 < (q.residual z u).natAbs :=
      Int.natAbs_pos.mpr fun e => he.2 (Int.sub_eq_zero.mp e)
    have ht : 2^v.length ≤ 2^(q.b+2) :=
      Nat.le_trans (factor_bound ((pool_nodup _ _).filter _)
        (fun p h => (hv p h).1) (fun p h => (hv p h).2) hp) (residual_le hq z u)
    exact Nat.le_trans ((Nat.pow_le_pow_iff_right (by decide)).mp ht)
      (by unfold bound; omega)
  · rw [hit_no he,Nat.mul_zero]
    exact Nat.le_of_eq (mass_vanish fun p _ =>
      hit_no fun h => he ⟨(test_parent h.1).1,h.2⟩)

def falseMass (q : Chart) (ys : List Cell) (L : Nat) :=
  mass ys fun z => mass (cuts z.2 q.plan.x) fun u => hit (q.falseHit L z u)

def trueMass (q : Chart) (ys : List Cell) :=
  mass ys fun z => mass (cuts z.2 q.plan.x) fun u => hit (q.x z u + q.y z u = q.target z)

def trialCost (q : Chart) (ys : List Cell) (L : Nat) :=
  mass ys fun z => mass (cuts z.2 q.plan.x) fun u => hit (q.test L z u)

theorem trial_split (q : Chart) (ys : List Cell) (L : Nat) :
    q.trialCost ys L = q.trueMass ys + q.falseMass ys L := by
  rw [trialCost,trueMass,falseMass,← mass_add]
  apply mass_congr
  intro z _
  rw [← mass_add]
  apply mass_congr
  intro u _
  by_cases he : q.x z u + q.y z u = q.target z
  · simp [he,q.always L _ _ he,falseHit]
  · simp [he,falseHit]

theorem trial_eq (q : Chart) (ys : List Cell) (L : Nat) :
    (q.trialCost ys L : Int) = total ys (q.moment L 0 0) := by
  rw [trialCost,mass_as_total]
  apply total_congr
  intro z _
  rw [mass_as_total,moment]
  apply total_congr
  intro u _
  unfold hit
  split <;> simp

theorem trial_le (q : Chart) (L : Nat) {ys : List Cell} (hy : ys ⊆ q.domain k) :
    q.trialCost ys L ≤ ys.length * binom k q.plan.x := by
  apply mass_bound
  intro z hz
  have h : pop z.2 = k := (mem_cells.mp (List.mem_filter.mp (hy hz)).1).2.2
  rw [← h,← cuts_card,← length_by_decide]
  exact List.length_filter_le ..

theorem false_sum (hq : q.bounded) (k L : Nat) (ys : List Cell) :
    mass (q.primesFor k) (fun p => q.falseMass ys (p*L)) ≤
    (q.bound+2) * q.falseMass ys L := by
  unfold falseMass
  rw [mass_swap,← mass_mul_left]
  apply mass_le
  intro z _
  rw [mass_swap,← mass_mul_left]
  exact mass_le fun u _ => prime_hits hq k L z u

def choosePrime (q : Chart) (k : Nat) (ys : List Cell) (L : Nat) :=
  select (q.primesFor k) 0 (fun p => q.trialCost ys (p*L))

def filters (q : Chart) (k : Nat) (ys : List Cell) : Nat → List Nat
  | 0 => []
  | i+1 =>
    let l := q.filters k ys i
    q.choosePrime k ys l.prod :: l

theorem chosen (q : Chart) (hk : k = q.plan.k) (ys : List Cell) (L : Nat) :
    q.choosePrime k ys L ∈ q.primesFor k :=
  (select_spec (q.pool_pos hk) 0 (fun p => q.trialCost ys (p*L))).1

theorem filters_legal (q : Chart) (hk : k = q.plan.k) (ys : List Cell) (i : Nat) :
    q.legal k (q.filters k ys i) := by
  induction i with
  | zero => simp [legal,filters]
  | succ i ih =>
    rw [filters]
    exact List.forall_mem_cons.mpr ⟨q.chosen hk _ _,ih⟩

@[simp] theorem filters_length (q : Chart) (k : Nat) (ys : List Cell) (i : Nat) :
    (q.filters k ys i).length = i := by induction i <;> simp [filters, *]

theorem chosen_shrink (hq : q.bounded) (hk : k = q.plan.k) (ys : List Cell) (L : Nat) :
    4*factor q.plan.capacity * q.falseMass ys (q.choosePrime k ys L * L) ≤ q.falseMass ys L := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q.bound+2 by omega)
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (q.pool_card hk))
  apply Nat.le_trans _ (false_sum hq k L ys)
  rw [← mass_const]
  apply mass_le
  intro p hp
  have h := (select_spec (q.pool_pos hk) 0 (fun p => q.trialCost ys (p*L))).2 p hp
  rw [trial_split,trial_split] at h
  exact Nat.le_of_add_le_add_left h

theorem shrink (hq : q.bounded) (hk : k = q.plan.k) {ys : List Cell} (hy : ys ⊆ q.domain k)
    (i : Nat) :
    (4*factor q.plan.capacity)^i * q.falseMass ys (q.filters k ys i).prod ≤ ys.length * q.plan.choices := by
  induction i with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact Nat.le_trans (Nat.le_add_left _ _) (by
      rw [← trial_split,SplitPlan.choices,← hk]; exact q.trial_le _ hy)
  | succ i ih =>
    simp only [filters,List.prod_cons,Nat.pow_succ]
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (chosen_shrink hq hk ys _)) ih

theorem half (hq : q.bounded) (hk : k = q.plan.k) {ys : List Cell} (hy : ys ⊆ q.domain k) :
    2 * (ys.filter (fun z => decide (q.certificate (q.filters k ys steps).prod z ≠ 0))).length ≤
      ys.length := by
  let L := (q.filters k ys steps).prod
  rw [length_by_decide]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q.plan.choices from q.plan.choices_pos)
  rw [← Nat.mul_assoc,Nat.mul_comm q.plan.choices ys.length]
  apply Nat.le_trans _ (shrink hq hk hy steps)
  apply Nat.mul_le_mul _ (mass_le fun z _ => q.fail_union L z)
  apply Nat.le_trans _ (amplification_strict q.plan.capacity)
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt q.plan.capacity_hi)

end Chart
end MSSC
