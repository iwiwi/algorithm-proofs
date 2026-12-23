module

public import RangeLIS.Ledger

@[expose] public section

/-!
Total charge of the source setup and the reserved independent question.
The setup factor is expressed using only elementary arithmetic.
-/

namespace RangeLIS

/-- Preprocessing and space factor with two-moment searches. -/
def packetSetupFactor (s : Schedule) (n : Nat) :=
  let H := logN n
  let m := wideLimit s H
  let u := (H/m+m/2+1)/2+1
  let B := max 4 m
  let D := H/(B*B)+1
  let r := H*32/(H/B+1)+1
  (H+2)^13 * 2^(u*23+(D+1)*r)

end RangeLIS

namespace RangeLIS.Blocks
open Fast

def inflation (sched : Schedule) (H : Nat) := width (extraBits H (tuning sched H))
def runConstant (v : Nat) := 3000000+10000000000*v

variable {sched : Schedule} {H n v i j C M : Nat}

theorem unitProduct (sched : Schedule) (hp : 0 < H) :
    (buildFactors H (tuning sched H).u n).Bound 11 22 0 (20000000*inflation sched H)
      (byWidth H (tuning sched H)) := by
  let z := extraBits H (tuning sched H)
  have high : width z+1 ≤ 2*inflation sched H := by
    change width z+1 ≤ 2*width z
    have := width_pos z; omega
  have cost := perWidth sched hp
  simp only [searchFactors,Factors.Bound,buildFactors,Nat.pow_one,Nat.pow_zero,Nat.mul_one] at cost ⊢
  apply Nat.le_trans cost
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ high))
  exact Nat.le_of_eq (by rw [show 20000000=10000000*2 by decide]; ac_rfl)

def pays (sched : Schedule) (H n s : Nat) :=
  (buildFactors H (tuning sched H).u n).Bound 12 22 1 (2000000000*inflation sched H) s

theorem setupProduct (sched : Schedule) (eq : H = logN n) :
    pays sched H n (construction sched H n+1) := by
  have hp : 0 < H := eq.symm ▸ log_positive n
  let f := buildFactors H (tuning sched H).u n
  have h := f.first.sub (show H+1 ≤ H+2 by omega)
  have w := (f.third.byLeft 2).sub (show width H ≤ 2*(n+1) by rw [eq]; exact log_small _)
  have tree := (h.mul (w.mul (unitProduct sched hp))).sub (treeBound ..)
  have boot := (bootProduct H (tuning sched H).u n).plus (f.first.byLeft 16)
  have test := h.plus ((f.first.sub (Nat.succ_le_succ (log_below H))).byRight 1)
  have seam := (w.mul ((test.plus test).add 1)).add 1
  have all := (boot.plus (h.plus (seam.plus tree))).add 1
  refine all.pad (by decide) (by decide) (by decide) ?_
  have : 0 < inflation sched H := width_pos _
  omega

theorem reserveProduct (sched : Schedule) (hp : 0 < H) (n : Nat) :
    pays sched H n (askTime H (tuning sched H)+1) := by
  let f := buildFactors H (tuning sched H).u n
  have l := log_below H
  have j := log_shrink (log_two hp)
  have := wideUpper sched H
  have a := Nat.le_trans (width_mono this) (log_small (logN H))
  have len := (f.first.byLeft 2).sub (show width (wideLimit sched H) ≤ 2*(H+2) by omega)
  have span := (f.first.byLeft 2).sub (show wideLimit sched H+2 ≤ 2*(H+2) by omega)
  have r := queryProduct sched hp
  simp only [Factors.Bound,askFactors,Nat.pow_one,Nat.pow_zero,Nat.one_mul] at r
  rw [show 4 = 2*2 by decide, Nat.pow_mul] at r
  have c := ((span.square.square.mul len).byLeft 33000).sub r
  refine c.pad (by decide) (by decide) (by decide) ?_
  have : 0 < inflation sched H := width_pos _
  omega

theorem explicitFactor (sched : Schedule) (n : Nat) :
    let H := logN n
    packetSetupFactor sched n = (H+2)^13 * width (tuning sched H).u ^ 23 * inflation sched H := by
  simp only [packetSetupFactor,inflation,extraBits,Tuning.u,Tuning.rounds,tuning,packetBase,
    knob,initialSize,fanWidth,target,levelCount,sortHeight,rankDigits,width,
    ←Nat.pow_mul 2 _ 23]
  rw [Nat.pow_add 2 (_*23),Nat.mul_assoc]

theorem fullCost (steps : i ≤ j*v) (bound : pays sched (logN n) n j) :
    charge n i * RangeLIS.fanout (.wide sched) n ≤
      runConstant v*(n+1)*packetSetupFactor sched n := by
  let H := logN n
  let t := tuning sched H
  let f := buildFactors H t.u n
  have h := f.first.sub (show H ≤ H+2 by omega)
  have radix : radixBits (.wide sched) H ≤ t.u := by
    simp only [t,Tuning.u,tuning,knob,initialSize,target,radixBits,fanWidth]; omega
  have digits := f.second.sub (show RangeLIS.fanout (.wide sched) n ≤ width t.u from width_mono radix)
  unfold pays at bound
  have total := ((((f.third.byLeft 20).plus ((bound.byRight v).sub steps)).mul h).mul digits)
  have b : charge n i * RangeLIS.fanout (.wide sched) n ≤
      (runConstant v*inflation sched H)*((H+2)^13*width t.u^23*(n+1)) := by
    have pad : ((20+2000000000*inflation sched H*v)*1)*1 ≤ runConstant v*inflation sched H := by
      have : 0 < inflation sched H := width_pos _
      simp only [runConstant,Nat.mul_one,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm v (inflation sched H)]
      omega
    simpa only [Factors.Bound,f,H,t,buildFactors,Nat.zero_max,Nat.add_zero,Nat.max_self,
      Nat.pow_one,Nat.mul_one,charge] using (total.pad (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) pad)
  apply Nat.le_trans b
  rw [explicitFactor]
  exact Nat.le_of_eq (by unfold H t; ac_rfl)

theorem joint (pre : charge n i * RangeLIS.fanout (.wide sched) n ≤ C*(n+1)*packetSetupFactor sched n)
    (ask : charge n j * RangeLIS.fanout (.wide sched) n ≤ M*(n+1)*packetSetupFactor sched n) :
    charge n (i+j) * RangeLIS.fanout (.wide sched) n ≤ (C+M)*(n+1)*packetSetupFactor sched n := by
  rw [Nat.add_mul,Nat.add_mul]
  apply Nat.le_trans _ (Nat.add_le_add pre ask)
  unfold charge
  rw [←Nat.add_mul,←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end RangeLIS.Blocks

/-!
Absorb the additional rank and packet bits into the wide schedule.
All asymptotic constants are uniform in the input and the questions.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {sched : Schedule} {H n C i : Nat}

theorem refinementLimit (sched : Schedule) (H : Nat) :
    let m := wideLimit sched H
    extraBits H (tuning sched H) ≤ 264*(H/m+m/2) := by
  let m := wideLimit sched H
  let B := packetBase sched H
  let a := H/(B*B)
  have big : 2 ≤ m := wideTwo sched H
  have b : B ≤ 4*(m/2) := by unfold B packetBase m at *; omega
  have ratio : a*(B*B) ≤ H := Nat.div_mul_le_self ..
  have le : a*B ≤ H/m := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left a (Nat.mul_le_mul_left B (Nat.le_max_right ..))) ratio
  have r : (tuning sched H).rounds H ≤ 33*B := by
    have : (tuning sched H).rounds H ≤ 32*B+1 := collisionBound sched H
    have : 4 ≤ B := packetBase_four sched H
    omega
  change (a+1+1)*(tuning sched H).rounds H ≤ 264*(H/m+m/2)
  apply Nat.le_trans (Nat.mul_le_mul_left _ r)
  rw [Nat.succ_mul,Nat.succ_mul,show a*(33*B) = 33*(a*B) by ac_rfl]
  omega

def growthScale := 160

theorem factorLimit (sched : Schedule) (n : Nat) :
    packetSetupFactor sched n ≤ (setupFactor (.wide sched) n)^growthScale := by
  let H := logN n
  let m := wideLimit sched H
  let u := (tuning sched H).u
  let a := H/m+m/2
  have big : 2 ≤ m := wideTwo sched H
  have len : u ≤ 2*a := by
    have lo : 1 ≤ a := Nat.le_trans (show 1 ≤ m/2 by omega) (Nat.le_add_left ..)
    change (a+1)/2+1 ≤ _
    omega
  have e : u*23+extraBits H (tuning sched H) ≤ 2*a*growthScale := by
    have bound : extraBits H (tuning sched H) ≤ 264*a := refinementLimit sched H
    unfold growthScale; omega
  have left := Nat.pow_le_pow_right (Nat.succ_pos (H+1)) (show 13 ≤ 8*growthScale by decide)
  have right := Nat.pow_le_pow_right (by decide : 0 < 2) e
  rw [explicitFactor]
  change (H+2)^13 * (2^u)^23 * 2^(extraBits H (tuning sched H)) ≤ ((H+2)^8*2^(2*a))^growthScale
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_assoc,←Nat.pow_add]
  exact Nat.mul_le_mul left right

theorem setupGrowth (e : i ≤ C*(n+1)*packetSetupFactor sched n) (d : Nat)
    (ok : sched.fits (4*(growthScale*d))) :
    i^d ≤ C^d * penalty (growthScale*d) * (n+1)^(d+1) := by
  have h := Nat.le_trans e (Nat.mul_le_mul_left _ (factorLimit sched n))
  apply Nat.le_trans (Nat.pow_le_pow_left h d)
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (overhead_subpower (.wide sched) n (growthScale*d) ok))
  exact Nat.le_of_eq (by rw [Nat.pow_succ (n+1) d]; ac_rfl)

theorem factorSmall (sched : Schedule) (n : Nat) :
    let L := logN (logN n)
    packetFactor sched n ≤ 2*(L+2)*setupFactor .batch L := by
  let H := logN n
  let L := logN H
  have le := wideUpper sched H
  have first := Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right le 2) 5)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (show 5 ≤ 8 by decide))
  have big : (wideLimit sched H+2)^5 ≤ setupFactor .batch L :=
    Nat.le_trans first (Nat.le_mul_of_pos_right _ (width_pos _))
  have len : width (wideLimit sched H) ≤ 2*(L+2) :=
    Nat.le_trans (Nat.le_trans (width_mono le) (log_small L)) (by omega)
  have common := Nat.mul_le_mul big len
  rw [Nat.mul_comm (setupFactor .batch L)] at common
  cases sched with
  | star =>
    have small : logStar H+1 ≤ L+2 := by
      by_cases lo : H < 4
      · rw [star_low lo]; omega
      rw [star_high (by omega)]
      have : logStar (logN H) ≤ L := star_small _
      omega
    have : 0 < setupFactor .batch L := Nat.mul_pos (Nat.pow_pos (by omega)) (width_pos _)
    exact Nat.le_trans small (Nat.le_trans (by omega : L+2 ≤ 2*(L+2)) (Nat.le_mul_of_pos_right _ this))
  | _ => exact common

def shortPenalty (d : Nat) := 2^d*penalty d

theorem answerGrowth (e : i ≤ C*packetFactor sched n) (d : Nat) :
    i^d ≤ C^d * shortPenalty d * (logN (logN n)+2)^(d+1) := by
  let L := logN (logN n)
  have le := Nat.le_trans e (Nat.mul_le_mul_left _ (factorSmall sched n))
  apply Nat.le_trans (Nat.pow_le_pow_left le d)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow]
  have c : setupFactor .batch L ^ d ≤ penalty d * (L+2) := Nat.le_trans (overhead_subpower .batch L d (fun _ h => by cases h))
    (Nat.mul_le_mul_left _ (Nat.le_succ (L+1)))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c))
  exact Nat.le_of_eq (by rw [Nat.pow_succ (logN (logN n)+2) d]; unfold shortPenalty L; ac_rfl)

theorem eventuallySmall (sched : Schedule) (d : Nat) :
    ∃ N, ∀ n, N ≤ n → d*packetFactor sched n ≤ logN n := by
  let B := 2*d+512
  refine ⟨width (width B),?_⟩
  intro n le
  let H := logN n
  let L := logN H
  have high : B ≤ L := by
    apply Nat.le_of_not_lt
    intro bad
    have l : H < width B := Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) (log_cover H))
      (width_mono (Nat.le_of_lt bad))
    have g : n < width (width B) :=
      Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) (log_cover n)) (width_mono (Nat.le_of_lt l))
    omega
  have rate : 2*2*(d*packetFactor sched n) ≤ width L := by
    have a := Nat.le_trans (factorSmall sched n) (Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 (show L+2 ≤ width (logN L) from log_cover L))
      (Nat.le_trans (CPU.uniform_factor .batch L)
        (Nat.mul_le_mul_left _ (Nat.le_of_lt (log_cover L)))))
    have w : d ≤ width d := Nat.le_of_lt Nat.lt_two_pow_self
    apply Nat.le_trans (Nat.mul_le_mul_left (2*2) (Nat.mul_le_mul w a))
    change 2^2 * (2^d * (2^1 * 2^(logN L) * (2^64 * 2^(logN L)))) ≤ 2^L
    have := scaled_log L 4 (log_positive _)
    simp only [←Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold B at high; omega
  have b : width L ≤ 2*(H+1) := log_small H
  have pos : 0 < H := log_positive n
  change _ ≤ H
  omega

end RangeLIS.Blocks

/-!
A direct polynomial bound for addressability, independent of the constants
used to express subpolynomial growth.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {H n C j : Nat}

variable {sched : Schedule}

theorem rankLinear (sched : Schedule) (hp : 0 < H) : extraBits H (tuning sched H) ≤ 66*H := by
  let t := tuning sched H
  have b : t.m ≤ H := (tuned sched hp).span
  have p : 0 < t.m := (tuned sched hp).scale
  have q : t.D ≤ t.m := by
    have v : 0 < packetBase sched H := Nat.lt_of_lt_of_le (by decide) (packetBase_four sched H)
    exact Nat.succ_le_succ (Nat.div_le_div_left (Nat.le_mul_of_pos_left _ v) v)
  have z : t.m*t.rounds H ≤ 33*H := by
    change t.m * (H*32/t.m+1) ≤ _
    rw [Nat.mul_succ]
    have := Nat.mul_div_le (H*32) t.m
    omega
  have grow := Nat.mul_le_mul_right (t.rounds H) (show t.D+1 ≤ t.m+t.m by omega)
  rw [Nat.add_mul t.m] at grow
  change (t.D+1)*t.rounds H ≤ _
  omega

theorem addressFactor (sched : Schedule) (n : Nat) :
    packetSetupFactor sched n ≤ width 36 * width (102*logN n) := by
  let H := logN n
  have hp : 0 < H := log_positive n
  have t : (tuning sched H).u ≤ H+1 := (tuned sched hp).stride
  have v := log_below H
  have e := rankLinear sched hp
  have small := Nat.pow_le_pow_left (show H+2 ≤ width (logN H) from log_cover H) 13
  rw [explicitFactor]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small))
  unfold inflation width
  rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change logN H*13 + (tuning sched H).u*23 + extraBits H (tuning sched H) ≤ 36+102*H
  omega

end RangeLIS.Blocks

namespace RangeLIS.CPU
open Blocks

/-- A linear word length. The constant width offset depends only on the two fixed programs. -/
def packetBits (k n : Nat) := bits (k + 102*logN n) n

def packetOffset (L : List Code) (M C : Nat) := logN (scaleOf L M (C*width 36))

variable {sched : Schedule} {n C t : Nat}

theorem packetFit (S n : Nat) :
    (packetBits (logN S) n+1)*(S*width (102*logN n)*(n+1)^2) < 2^packetBits (logN S) n := by
  let m := logN S + 102*logN n + 2*logN n + 4
  have l : 2*m+1 ≤ 2^m := double_power (by unfold m; omega)
  have r : S*width (102*logN n)*(n+1)^2 < 2^m := by
    have a := Nat.lt_trans (Nat.lt_succ_self S) (log_fit S)
    have b := Nat.pow_le_pow_left (Nat.le_of_lt (log_fit n)) 2
    rw [←Nat.pow_mul,Nat.mul_comm (logN n) 2] at b
    have c := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right a (width_pos (102*logN n)))
      (Nat.pow_pos (n := 2) (by omega : 0 < n+1))
    apply Nat.lt_of_lt_of_le c
    apply Nat.le_trans (Nat.mul_le_mul_left _ b)
    unfold width
    rw [←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold m; omega)
  change (2*m+1)*(S*width (102*logN n)*(n+1)^2) < 2^(2*m)
  rw [Nat.two_mul,Nat.pow_add]
  rw [Nat.two_mul] at l
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ l)
    (Nat.mul_lt_mul_of_pos_left r (Nat.pow_pos (by decide)))

theorem packetPrice
    (a : charge n t * fanout (.wide sched) n ≤ C*(n+1)*packetSetupFactor sched n) :
    (20*(n+1)+t)*fanout (.wide sched) n ≤ (C*width 36*width (102*logN n))*(n+1)^2 := by
  have le : 20*(n+1)+t ≤ charge n t := Nat.le_mul_of_pos_right _ (log_positive _)
  apply Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ le) a)
  have b := Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) (n+1)) (addressFactor sched n)
  rw [Nat.mul_assoc C]
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  exact Nat.le_of_eq (by ac_rfl)

theorem packetSized (a : charge n t * fanout (.wide sched) n ≤ C*(n+1)*packetSetupFactor sched n)
    (L : List Code) (M : Nat) :
    let w := packetBits (packetOffset L M C) n
    Allows (.wide sched) w n L t ∧
      cost M n (fanout (.wide sched) n) (2*gas w (64*(n+1)+t)) < 2^w := by
  have hi := base_ineq (fanout_pos ..) (packetPrice a) L M
  have le : scaleOf L M (C*width 36*width (102*logN n)) ≤
      scaleOf L M (C*width 36)*width (102*logN n) := by
    have v := Nat.le_mul_of_pos_right (bookSize L+M+2000000) (width_pos (102*logN n))
    rw [scaleOf,scaleOf,Nat.add_mul, Nat.mul_assoc 301000]
    exact Nat.add_le_add_right v _
  have w : logN n+1 < packetBits (packetOffset L M C) n := by unfold packetBits bits; omega
  exact allocations (by unfold packetBits bits; omega) (plan_ok (.wide sched) w)
    (large_ineq (Nat.le_trans hi (Nat.mul_le_mul_right _ le)) (packetFit _ _))

theorem packetWidth (k n : Nat) : packetBits k n + 1 ≤ (2*(k+102)+13)*logN n := by
  have v := bits_bound k n
  rw [show 2*(k+102)+13=2*k+13+204 by omega,Nat.add_mul]
  unfold packetBits bits
  unfold bits at v
  omega

end RangeLIS.CPU
