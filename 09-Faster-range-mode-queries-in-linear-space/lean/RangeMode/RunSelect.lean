module

public import RangeMode.RunDivisorBound
public import RangeMode.Directory

@[expose] public section

/-! The search may use any score function that differs from the
nonzero collision count by an unknown additive constant. -/
namespace RangeMode.Run
open Probe

def hits (m : Nat) : List Nat → Nat
  | [] => 0
  | d::ds => bit (decide (m ∣ d)) + hits m ds

theorem hits_le (m : Nat) (xs : List Nat) : hits m xs ≤ xs.length := by
  induction xs with
  | nil => simp [hits]
  | cons d ds ih =>
    have := bit_le (decide (m ∣ d))
    rw [hits,List.length_cons]; omega

theorem one_divisor {d k K h m : Nat} (hk : 0 < k) (hd : 0 < d)
    (hK : constant k ^ (2^k) * d ≤ K^k) :
    total h (fun i => bit (decide (m*(h+i) ∣ d))) ≤
      K*bit (decide (m ∣ d)) := by
  by_cases hmd : m ∣ d
  · simp only [hmd,decide_true,show bit true = 1 from rfl,Nat.mul_one]
    obtain ⟨xs,hx,hy⟩ := divisors hk hd
    let ys := xs.map (·-h)
    have hu : ys.length ≤ K := by
      rw [show ys.length = xs.length from List.length_map _]
      exact (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hk)).mp (Nat.le_trans hy hK)
    apply Nat.le_trans _ (Nat.le_trans (total_mem h ys) hu)
    apply total_le
    intro i _
    by_cases hc : m*(h+i) ∣ d
    · have he := hx (h+i) (Nat.dvd_trans (Nat.dvd_mul_left (h+i) m) hc)
      have hm : i ∈ ys := List.mem_map.mpr ⟨h+i,he,by omega⟩
      simp [hm,hc]
    · simp [hc,bit]
  · rw [total_eq_zero]
    · exact Nat.zero_le _
    · exact fun i _ => decide_eq_false (fun he => hmd (Nat.dvd_trans (Nat.dvd_mul_right _ _) he))

theorem average {ds : List Nat} {k K : Nat} (hk : 0 < k)
    (hd : ∀ d ∈ ds, 0 < d ∧ constant k ^ (2^k) * d ≤ K^k) (h m : Nat) :
    total h (fun i => hits (m*(h+i)) ds) ≤ K*hits m ds := by
  induction ds with
  | nil => simp [hits,total_const]
  | cons d ds ih =>
    obtain ⟨hl,hu⟩ := hd d (by simp)
    simp only [hits,total_add]
    rw [Nat.mul_add K]
    exact Nat.add_le_add (one_divisor hk hl hu) (ih (fun t ht => hd t (by simp [ht])))

def step (score : Nat → Nat) (h m : Nat) :=
  let f := fun i => score (m*(h+i))
  let cap := f (Directory.champion f h)
  h + Directory.champion (fun i => cap-f i) h

theorem step_range (score : Nat → Nat) {h : Nat} (hh : 0 < h) (m : Nat) :
    h ≤ step score h m ∧ step score h m < 2*h := by
  unfold step; dsimp only
  refine ⟨Nat.le_add_right _ _,?_⟩
  rw [Nat.two_mul]; exact Nat.add_lt_add_left (Directory.champion_spec hh _).1 _

theorem step_min (score : Nat → Nat) {h : Nat} (hh : 0 < h) (m : Nat) :
    ∀ i < h, score (m*step score h m) ≤ score (m*(h+i)) := by
  let f := fun i => score (m*(h+i))
  let cap := f (Directory.champion f h)
  let u := Directory.champion (fun i => cap-f i) h
  obtain ⟨hl,ho⟩ := Directory.champion_spec hh (fun i => cap-f i)
  have hb : f u ≤ cap := (Directory.champion_spec hh f).2 _ hl
  intro i hi
  have hc : cap-f i ≤ cap-f u := ho i hi
  change f u ≤ f i
  omega

theorem step_decrease {ds : List Nat} {k K h z : Nat} (hk : 0 < k) (hh : 0 < h)
    (hd : ∀ d ∈ ds, 0 < d ∧ constant k ^ (2^k) * d ≤ K^k)
    {score : Nat → Nat} (he : ∀ x, score x = hits x ds + z) (m : Nat) :
    h*hits (m*step score h m) ds ≤ K*hits m ds := by
  apply Nat.le_trans _ (average hk hd h m)
  rw [← total_const]
  apply total_le
  intro i hi
  have hv := step_min score hh m i hi
  rw [he,he] at hv; omega

end RangeMode.Run
