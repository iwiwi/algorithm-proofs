module

public import RangeMode.PackedPlan

@[expose] public section

/-! Choose a small fixed list of pivots deterministically. Each legal
pair of endpoints will either have a sampled pivot with few better
choices, or it is covered by the exception directory. -/
namespace RangeMode.Packed
open Probe Patch

def more (d : Nat) (v : Nat → Nat) (x : Nat) :=
  total d fun i => bit (decide (x < v i))

theorem more_anti {x y d : Nat} (v : Nat → Nat) (h : x ≤ y) : more d v y ≤ more d v x := by
  apply count_le
  intro i _ ha; simpa using Nat.lt_of_le_of_lt h (of_decide_eq_true ha)

theorem crossing {d B : Nat} {v : Nat → Nat} (hp : 0 < d) (hb : 0 < B)
    (hv : B ≤ more d v 0) : ∃ x, B ≤ more d v x ∧ more d v (x+1) < B := by
  have hh : ∀ t, more d v t < B → ∃ x, B ≤ more d v x ∧ more d v (x+1) < B := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro h
      by_cases he : B ≤ more d v t
      · exact ⟨t,he,h⟩
      · exact ih (by omega)
  apply hh (v (Directory.champion v d))
  have hk := Directory.champion_spec hp v
  rw [more,total_eq_zero]
  · exact hb
  · intro i hi; exact decide_eq_false (Nat.not_lt.mpr (hk.2 i hi))

def near (d B : Nat) (v : Nat → Nat) (p : Nat) :=
  decide (0 < v p ∧ more d v (v p) < B)

theorem many_near {d B : Nat} {v : Nat → Nat} (hp : 0 < d) (hb : 0 < B)
    (hv : B ≤ more d v 0) : B ≤ total d (fun p => bit (near d B v p)) := by
  obtain ⟨x,hx,hu⟩ := crossing hp hb hv
  apply Nat.le_trans hx
  apply count_le
  intro p _ ha
  have he := of_decide_eq_true ha
  exact decide_eq_true ⟨by omega,Nat.lt_of_le_of_lt (more_anti v he) hu⟩

abbrev Want := Nat → Nat → Nat → Bool

namespace Plan

def hits (z : Plan) (f : Want) (u : Nat → Nat → Bool) (p : Nat) :=
  square z.Q fun i j => bit (u i j && f i j p)

def choose (z : Plan) (f : Want) (u : Nat → Nat → Bool) :=
  Directory.champion (z.hits f u) z.D

def uncovered (z : Plan) (f : Want) : Nat → Nat → Nat → Bool
  | 0 => fun _ _ => true
  | s+1 =>
    let old := z.uncovered f s
    let p := z.choose f old
    fun i j => old i j && !(f i j p)

def pivot (z : Plan) (f : Want) (s : Nat) :=
  z.choose f (z.uncovered f s)

theorem pivot_lt (z : Plan) (f : Want) (s : Nat) : z.pivot f s < z.D :=
  (Directory.champion_spec z.dp _).1

theorem missing (z : Plan) (f : Want) (s i j : Nat) :
    z.uncovered f s i j = true ↔ ∀ x < s, f i j (z.pivot f x) = false := by
  induction s with
  | zero => simp [uncovered]
  | succ s ih =>
    rw [uncovered,Bool.and_eq_true,show ∀ b : Bool, (!b) = true ↔ b = false from by decide,ih]
    change _ ∧ f i j (z.pivot f s) = false ↔ _
    constructor
    · rintro ⟨h,hx⟩ x hx'
      by_cases he : x = s
      · rwa [he]
      exact h x (by omega)
    · intro h
      exact ⟨fun _ hx => h _ (by omega),h _ (by omega)⟩

def lost (z : Plan) (f : Want) (s : Nat) :=
  square z.Q fun i j => bit (z.uncovered f s i j)

theorem split_count (z : Plan) (f : Want) (s : Nat) :
    z.lost f (s+1)+z.hits f (z.uncovered f s) (z.pivot f s) = z.lost f s := by
  rw [lost,hits,lost,← square_add]
  apply total_congr; intro i _
  apply total_congr; intro j _
  rw [uncovered]
  unfold pivot
  dsimp only
  cases z.uncovered f s i j <;> cases f i j (z.choose f (z.uncovered f s)) <;> rfl

def Plenty (z : Plan) (f : Want) :=
  ∀ i < z.Q, ∀ j < z.Q, z.B ≤ total z.D (fun p => bit (f i j p))

theorem progress {z : Plan} {f : Want} (h : z.Plenty f) (s : Nat) :
    z.lost f s + z.t*z.lost f (s+1) ≤ z.t*z.lost f s := by
  let u := z.uncovered f s
  have ht : z.B*z.lost f s ≤ total z.D (z.hits f u) := by
    unfold lost hits
    rw [← square_flip,← square_scale]
    apply square_le
    intro i hi j hj
    change z.B * bit (u i j) ≤ _
    cases hu : u i j with
    | false => simp [bit]
    | true => simpa [hu,show bit true = 1 from rfl] using h i hi j hj
  have hg := Directory.champion_spec z.dp (z.hits f u)
  have hh : z.B*z.lost f s ≤ z.D*z.hits f u (z.pivot f s) :=
    Nat.le_trans ht (total_bound hg.2)
  rw [z.d_eq,Nat.mul_assoc] at hh
  have he := Nat.le_of_mul_le_mul_left hh z.bp
  have hf := congrArg (z.t * ·) (z.split_count f s)
  rw [Nat.mul_add] at hf
  unfold u at he
  omega

theorem interval {z : Plan} {f : Want} (h : z.Plenty f) (s k : Nat) :
    (z.t+k)*z.lost f (s+k) ≤ z.t*z.lost f s := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hg := progress h (s+k)
    have ha := z.split_count f (s+k)
    have hm := Nat.mul_le_mul_left k (by omega : z.lost f (s+k+1) ≤ z.lost f (s+k))
    rw [Nat.add_mul,Nat.succ_mul,← Nat.add_assoc s k 1]
    rw [Nat.add_mul] at ih
    omega

theorem halves {z : Plan} {f : Want} (h : z.Plenty f) (r : Nat) :
    2^r * z.lost f (r*z.t) ≤ z.Q^2 := by
  induction r with
  | zero => simp [lost,uncovered,bit,square_const]
  | succ r ih =>
    have hm := interval h (r*z.t) z.t
    rw [Nat.add_mul,← Nat.mul_add] at hm
    have ha := Nat.le_of_mul_le_mul_left hm z.tpos
    rw [Nat.succ_mul,Nat.pow_succ,Nat.mul_assoc,Nat.two_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ha) ih

theorem few_missing {z : Plan} {f : Want} (h : z.Plenty f) : z.lost f z.s ≤ z.core := by
  have hh : z.s = 4*z.H*z.t := by rw [s,z.lanes]; ac_rfl
  have hv := halves h (4*z.H)
  have ht : z.t*z.W ≤ 2^(4*z.H) := by
    apply Nat.le_trans (Nat.mul_le_mul z.tw (Nat.le_refl _))
    rw [← Nat.pow_two]
    apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt z.small) _)
    rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [hh]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^(4*z.H))
  rw [z.grid_core,Nat.mul_comm z.core] at hv
  exact Nat.le_trans hv (Nat.mul_le_mul_right _ ht)

end Plan
end RangeMode.Packed
