module

public import Convolution.Wide.Supply

@[expose] public section
set_option autoImplicit false

/-!
Every round minimizes the number of surviving occurrences, including
repetitions of the same cut. The unchanging part cancels. Since the
residuals have bounded bit length the false part shrinks by half.
-/

namespace MSSC.Wide

def score (q : Query) (L : Nat) := (total (cube q.n) (counts q L)).toNat

def pick (q : Query) (L : Nat) := select (pool q.b) 0 (fun p => score q (p*L))

def modulus (q : Query) : Nat → Nat
  | 0 => 1
  | i+1 =>
    let L := modulus q i
    pick q L * L

def rounds (q : Query) := bits (score q 1) + 1

def bad (d : Int) (L : Nat) := (L:Int) ∣ d ∧ d ≠ 0
instance (d : Int) (L : Nat) : Decidable (bad d L) := by unfold bad; infer_instance

def noise (q : Query) (L : Nat) := mass (allRows q) fun d => hit (bad d L)
def valid (q : Query) := mass (allRows q) fun d => hit (d = 0)

variable {q : Query} {L p : Nat} {d : Int}

theorem score_eq (q : Query) (hp : 0 < L) : score q L = valid q + noise q L := by
  have h : total (cube q.n) (counts q L) =
      ((valid q + noise q L : Nat) : Int) := by
    rw [valid,noise,← mass_add,mass_as_total]
    conv => rhs; rw [allRows,total_flatMap]
    apply total_congr
    intro s hs
    rw [counts_eq hs hp]
    apply total_congr
    intro d _
    by_cases e : d=0
    · simp [e,divides,bad]
    · simp [divides,bad,e,hit]; split <;> simp
  rw [score,h,Int.toNat_natCast]

theorem parent (h : bad d (p*L)) : bad d L ∧ (p:Int) ∣ d := by
  unfold bad at h
  rw [Int.natCast_mul] at h
  exact ⟨⟨Int.dvd_trans (Int.dvd_mul_left ..) h.1,h.2⟩,Int.dvd_trans (Int.dvd_mul_right ..) h.1⟩

theorem few (hq : q.bounded) (hd : d ∈ allRows q) (L : Nat) :
    mass (pool q.b) (fun p => hit (bad d (p*L))) ≤ (q.b+2)*hit (bad d L) := by
  by_cases e : bad d L
  · rw [hit_yes e,Nat.mul_one,← length_by_decide]
    let v := (pool q.b).filter fun p => decide (bad d (p*L))
    have aux (p : Nat) (hp : p ∈ v) : Prime p ∧ p ∣ d.natAbs := by
      obtain ⟨h,g⟩ := List.mem_filter.mp hp
      have he : bad d (p*L) := of_decide_eq_true g
      exact ⟨(mem_primes.mp h).2,Int.natAbs_dvd_natAbs.mpr (parent he).2⟩
    apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    exact Nat.le_trans (factor_bound ((primes_nodup _).filter _)
      (fun p hp => (aux p hp).1) (fun p hp => (aux p hp).2)
      (Int.natAbs_pos.mpr e.2)) (all_bound hq hd)
  · rw [hit_no e,Nat.mul_zero]
    exact Nat.le_of_eq (mass_vanish fun _ _ => hit_no fun h => e (parent h).1)

theorem pick_mem (q : Query) (L : Nat) : pick q L ∈ pool q.b :=
  (select_spec (pool_pos q.b) 0 (fun p => score q (p*L))).1

theorem safe (q : Query) (i : Nat) :
    0 < modulus q i ∧ modulus q i ≤ top q.b ^ i := by
  induction i with
  | zero => simp [modulus]
  | succ i ih =>
    obtain ⟨h,g⟩ := mem_primes.mp (pick_mem q (modulus q i))
    rw [modulus,Nat.pow_succ,Nat.mul_comm (top q.b ^ i)]
    exact ⟨Nat.mul_pos g.pos ih.1,Nat.mul_le_mul (Nat.le_of_lt h) ih.2⟩

theorem halves_noise (hq : q.bounded) (hp : 0 < L) :
    2 * noise q (pick q L * L) ≤ noise q L := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q.b+2 by omega)
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (pool_size q.b))
  have hsum : mass (pool q.b) (fun p => noise q (p*L)) ≤ (q.b+2)*noise q L := by
    unfold noise
    rw [mass_swap,← mass_mul_left]
    exact mass_le fun _ hd => few hq hd L
  apply Nat.le_trans _ hsum
  rw [← mass_const]
  apply mass_le
  intro p h
  have u := (select_spec (pool_pos q.b) 0 (fun p => score q (p*L))).2 p h
  change score q (pick q L * L) ≤ score q (p*L) at u
  have v := (mem_primes.mp (pick_mem q L)).2.pos
  rw [score_eq q (Nat.mul_pos v hp),score_eq q (Nat.mul_pos (mem_primes.mp h).2.pos hp)] at u
  exact Nat.le_of_add_le_add_left u

theorem clean (hq : q.bounded) : noise q (modulus q (rounds q)) = 0 := by
  have h (i : Nat) : 2^i * noise q (modulus q i) ≤ score q 1 := by
    induction i with
    | zero => rw [Nat.pow_zero,Nat.one_mul,modulus,score_eq q (by decide)]; omega
    | succ i ih =>
      rw [Nat.pow_succ,modulus,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (halves_noise hq (safe q i).1)) ih
  by_cases e : noise q (modulus q (rounds q)) = 0
  · exact e
  exfalso
  have h₁ := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero e)) (h (rounds q))
  have h₂ := bits_pow_bound (score q 1)
  have hp : 0 < 2^bits (score q 1) := Nat.pow_pos (by decide)
  rw [rounds,Nat.pow_succ] at h₁
  omega

theorem correct (hq : q.bounded) : counts q (modulus q (rounds q)) = q.result := by
  funext s
  by_cases hs : s ∈ cube q.n
  · rw [counts_eq hs (safe q _).1,exact_hits hs]
    apply total_congr
    intro d hd
    have hall : d ∈ allRows q := List.mem_flatMap.mpr ⟨s,hs,hd⟩
    by_cases he : d = 0
    · simp [he,divides,zeros]
    · have hu : ¬(modulus q (rounds q):Int) ∣ d := by
        intro hdv
        have e : 1 ≤ noise q (modulus q (rounds q)) :=
          (show hit True ≤ noise q (modulus q (rounds q)) from
            union_cost (p := fun d => bad d (modulus q (rounds q))) fun _ => ⟨d,hall,hdv,he⟩)
        rw [clean hq] at e
        omega
      simp [divides,zeros,he,hu]
  · rw [counts,support_off _ hs,result_off _ hs]

end MSSC.Wide
