module

public import RangeLIS.WordInput

@[expose] public section

/-!
Explicit bounds for each schedule and uniform power estimates.
-/

/-! Explicit upper bounds on table construction and lookup. The
parameter k need only satisfy the checked tuning inequalities. -/

namespace RangeLIS

def logarithmSquare (H : Nat) := (H+2)*(H+2)

def workUnit (H k : Nat) := width (k+1)*(logarithmSquare H * (64*logarithmSquare H))
def workRate (H : Nat) (k : Gear) := logarithmSquare H * workUnit H k.inner * width k.span
def scaleRate (H : Nat) (k : Gear) := (H+2) * workRate H k

variable {H k : Nat}

theorem logarithm_bound (H : Nat) : H+2 ≤ logarithmSquare H :=
  Nat.le_mul_of_pos_right _ (by omega)

theorem search_square (H : Nat) : searchCost H H ≤ logarithmSquare H :=
  Nat.mul_le_mul_left _ (by omega : H+1 ≤ H+2)

theorem lookup_large_at (H k d : Nat) : 32*logarithmSquare H ≤ price H k d :=
  by
    have z := fee_mono H (Nat.succ_le_succ (Nat.zero_le (level k d)))
    apply Nat.le_trans _ z
    rw [levelsFee,show width 1 - 1 = 1 by decide,Nat.mul_one]
    exact Nat.le_succ _

theorem poll_bound (H k d : Nat) :
    pollCost H (price H k d) + 1 ≤ 3*price H k d := by
  have := logarithm_bound H
  have := search_square H
  have := lookup_large_at H k d
  unfold pollCost padCost duelCost
  omega

theorem lookup_large (H k : Nat) : 32*logarithmSquare H ≤ price H k H :=
  lookup_large_at H k H

theorem epoch_bound (H t : Nat) :
    epochCost H t + 1 ≤ 4*(logarithmSquare H * (t+1)) := by
  have b : bisectCost (H+1) t = (H+2)*(t+1) := rfl
  have i := Nat.le_mul_of_pos_left (t+1) (by omega : 0 < H+2)
  have h : exitCost H t + 1 ≤ 2*((H+2)*(t+1)) := by
    rw [exitCost,b]
    omega
  have a := Nat.mul_le_mul_left (H+2) h
  rw [show (H+2)*(2*((H+2)*(t+1))) = 2*(logarithmSquare H*(t+1)) by
    unfold logarithmSquare; ac_rfl] at a
  have c := Nat.mul_le_mul_right (t+1) (logarithm_bound H)
  change (H+2)*(t+1)+(H+2)*(exitCost H t+1)+1 ≤ _
  omega

theorem record_bound (H t : Nat) :
    recordCost H t + 1 ≤ 11*(logarithmSquare H * (t+1)) := by
  have e := epoch_bound H t
  have c := Nat.mul_le_mul_right (t+1) (logarithm_bound H)
  have a := Nat.le_mul_of_pos_left (t+1) (by omega : 0 < H+2)
  change (H+2)*(t+1) ≤ _ at c
  unfold recordCost stampCost
  rw [show bisectCost (H+1) t = (H+2)*(t+1) by rfl]
  omega

theorem price_bound (H k d : Nat) :
    price H k d ≤ 64*(logarithmSquare H * width (level k d)) := by
  have w := width_pos (level k d+1)
  have p := toll_pos H
  have e := Nat.mul_sub (toll H) (width (level k d+1)) 1
  rw [Nat.mul_one] at e
  have a := Nat.le_mul_of_pos_right (toll H) w
  have le : price H k d ≤ toll H * width (level k d+1) := by unfold price levelsFee; omega
  apply Nat.le_trans le
  rw [width_next,Nat.mul_add, toll]
  unfold logarithmSquare
  rw [Nat.mul_assoc]
  omega

/-- The number of entries and the time for one probe have
complementary exponents at every height. -/
theorem scheduled_price (H k d : Nat) :
    width (stride k d+1) * (logarithmSquare H * price H k d) ≤ workUnit H k := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (price_bound H k d)))
  have e : width (stride k d+1) * width (level k d) = width (k+1) := by
    rw [width,width,←Nat.pow_add]
    have := stride_le k d
    rw [show stride k d+1+level k d=k+1 by unfold level; omega]
    rfl
  unfold workUnit
  rw [←e]
  exact Nat.le_of_eq (by ac_rfl)

theorem unit_dominates (H k : Nat) :
    logarithmSquare H ≤ workUnit H k ∧ price H k H ≤ workUnit H k := by
  have a := Nat.le_trans (Nat.le_mul_of_pos_left _ (width_pos _)) (scheduled_price H k H)
  exact ⟨Nat.le_trans (Nat.le_mul_of_pos_right _ (price_pos ..)) a,
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by omega : 0 < H+2)
      (logarithm_bound H))) a⟩

theorem unit_pos (H k : Nat) : 1 ≤ workUnit H k := by
  have := logarithm_bound H
  have := (unit_dominates H k).1
  omega

theorem table_at_bound (H k d : Nat) : tableAt H k d ≤ 33*workUnit H k := by
  have t := record_bound H (pollCost H (price H k d))
  have p := Nat.mul_le_mul_left (logarithmSquare H) (poll_bound H k d)
  rw [show logarithmSquare H*(3*price H k d) = 3*(logarithmSquare H*price H k d) by ac_rfl] at p
  have le : branches (stride k d) ≤ width (stride k d+1) := by
    unfold branches
    rw [width_next]
    omega
  have a := Nat.mul_le_mul le (show recordCost H (pollCost H (price H k d))+1 ≤
      33*(logarithmSquare H*price H k d) by omega)
  rw [show width (stride k d+1)*(33*(logarithmSquare H*price H k d)) =
      33*(width (stride k d+1)*(logarithmSquare H*price H k d)) by ac_rfl] at a
  exact Nat.le_trans a (Nat.mul_le_mul_left _ (scheduled_price ..))

theorem table_max_bound (H k h : Nat) : tableMax H k h ≤ 33*workUnit H k := by
  induction h with
  | zero => exact Nat.zero_le _
  | succ h ih => exact Nat.max_le.mpr ⟨ih,table_at_bound ..⟩

theorem table_bound (H k : Nat) : tableSteps H k + 1 ≤ 34*workUnit H k := by
  have := table_max_bound H k H
  have := (unit_dominates H k).2
  have := lookup_large H k
  have := logarithm_bound H
  unfold tableSteps
  omega

end RangeLIS

/-! Sum all charged calls. Each query evaluates already indexed
profiles, so the number of terminals affects only the setup cost. -/

namespace RangeLIS

variable {H n m : Nat} {k : Gear}

theorem rate_plain (H : Nat) (k : Gear) :
    logarithmSquare H * workUnit H k.inner ≤ workRate H k :=
  Nat.le_mul_of_pos_right _ (width_pos k.span)

theorem rate_large (H : Nat) (k : Gear) :
    logarithmSquare H ≤ workRate H k ∧ workUnit H k.inner ≤ workRate H k := by
  have a : workUnit H k.inner ≤ workRate H k :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by omega : 0 < H+2)
      (logarithm_bound H))) (rate_plain H k)
  exact ⟨Nat.le_trans (unit_dominates H k.inner).1 a,a⟩

theorem rate_long (H : Nat) (k : Gear) :
    H+2 ≤ workRate H k ∧ workRate H k ≤ scaleRate H k ∧
      (H+2)*workUnit H k.inner ≤ workRate H k :=
  ⟨Nat.le_trans (logarithm_bound H) (rate_large H k).1,Nat.le_mul_of_pos_left _ (by omega),
    Nat.le_trans (Nat.mul_le_mul_right _ (logarithm_bound H)) (rate_plain H k)⟩

def queryRate (H : Nat) (k : Gear) := (H/k.span+1) * price H k.inner H

theorem group_number (H : Nat) (k : Gear) : H/k.span+1 ≤ H+2 := by
  have := Nat.div_le_self H k.span
  omega

theorem query_lower (H : Nat) (k : Gear) :
    logarithmSquare H ≤ queryRate H k ∧ queryRate H k ≤ workRate H k :=
  ⟨Nat.le_trans (by have := lookup_large H k.inner; omega : logarithmSquare H ≤ price H k.inner H)
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),Nat.le_trans
    (Nat.mul_le_mul (Nat.le_trans (group_number H k) (logarithm_bound H))
      (unit_dominates H k.inner).2) (rate_plain H k)⟩

theorem ask_total (H : Nat) (k : Gear) : perAsk H k + 1 ≤ 16 * queryRate H k := by
  have := logarithm_bound H
  have := search_square H
  have := (query_lower H k).1
  have := lookup_large H k.inner
  have p : evaluateCost H k.inner + 1 ≤ 2*price H k.inner H := by unfold evaluateCost; omega
  have e := Nat.mul_le_mul_left (H/k.span+1) p
  rw [show (H/k.span+1)*(2*price H k.inner H) = 2*queryRate H k by unfold queryRate; ac_rfl] at e
  have : (H+1)*(H+2) ≤ logarithmSquare H := Nat.mul_le_mul_right _ (Nat.le_succ _)
  unfold perAsk locateSteps boxCost padCost groupCost
  rw [Nat.add_sub_cancel]
  omega

theorem fan_total (H : Nat) (k : Gear) : (H+1)*fanCost H k.inner k.span ≤ 70*workRate H k := by
  have small : tableSteps H k.inner+2 ≤ 35*workUnit H k.inner := by
    have := unit_pos H k.inner
    have := table_bound H k.inner
    omega
  have m := Nat.mul_le_mul (Nat.le_succ (H+1)) (Nat.mul_le_mul
    (show branches k.span ≤ 2*width k.span from Nat.sub_le ..) (Nat.mul_le_mul_left (H+2) small))
  apply Nat.le_trans m
  change (H+2)*_ ≤ _
  unfold workRate logarithmSquare
  rw [show 70=2*35 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem index_total (H : Nat) (k : Gear) : perIndex H k ≤ 500*workRate H k := by
  have := logarithm_bound H
  have := search_square H
  have more : 2*(H+2) ≤ logarithmSquare H := Nat.mul_le_mul_right _ (by omega : 2 ≤ H+2)
  have h : histUnit H ≤ 3*logarithmSquare H := by unfold histUnit addCost; omega
  have a := Nat.mul_le_mul h (table_bound H k.inner)
  rw [show 3*logarithmSquare H*(34*workUnit H k.inner) =
    102*(logarithmSquare H*workUnit H k.inner) by rw [show 102 = 3*34 by decide]; ac_rfl] at a
  have := rate_plain H k
  have := rate_large H k
  have := fan_total H k
  unfold perIndex sectionCost
  omega

theorem startup_total (n H : Nat) (k : Gear) : bootSteps H n ≤ 8*((n+1)*scaleRate H k) := by
  have := rate_long H k
  have a := log_below H
  have b := Nat.mul_le_mul_left (n+1) (show H+2 ≤ scaleRate H k by omega)
  rw [Nat.succ_mul] at b
  have c : 2*(H+2) ≤ scaleRate H k := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega : 2 ≤ workRate H k)
  have d : scaleRate H k ≤ (n+1)*scaleRate H k := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold bootSteps tuneCost bufferCost
  omega

theorem prepare_total (n : Nat) (k : Gear) :
    prepareSteps (logN n) k n + 1 ≤ 1020*((n+1)*scaleRate (logN n) k) := by
  let H := logN n
  have step := Nat.mul_le_mul (show width H ≤ 2*(n+1) from log_small n) (index_total H k)
  have run := Nat.mul_le_mul (Nat.le_succ (H+1)) step
  rw [show (H+1).succ * (2*(n+1)*(500*workRate H k)) = 1000*((n+1)*scaleRate H k) by
    change (H+2)*_ = _
    unfold scaleRate
    rw [show 1000 = 2*500 by decide]
    ac_rfl] at run
  have := startup_total n H k
  have pos : 1 ≤ (n+1)*scaleRate H k :=
    Nat.mul_pos (Nat.succ_pos _) (by have := rate_long H k; omega)
  change bootSteps H n + ((H+1)*(width H*perIndex H k)) + 1 ≤ 1020*((n+1)*scaleRate H k)
  omega

theorem batch_total (le : m ≤ n) (k : Gear) :
    allCost (logN n) k n m + 1 ≤ 1050*((n+1)*scaleRate (logN n) k) := by
  have t := prepare_total n k
  have l := rate_long (logN n) k
  have s := Nat.le_trans (ask_total (logN n) k) (Nat.mul_le_mul_left 16 (Nat.le_trans (query_lower (logN n) k).2 l.2.1))
  have a := Nat.mul_le_mul (by omega : m ≤ n+1) s
  rw [show (n+1)*(16*scaleRate (logN n) k) = 16*((n+1)*scaleRate (logN n) k) by ac_rfl] at a
  have pos : 1 ≤ (n+1)*scaleRate (logN n) k := Nat.mul_pos (Nat.succ_pos _) (by omega)
  unfold allCost manyCost
  omega

end RangeLIS

namespace RangeLIS

/-- Exponent in the preprocessing factor, with H logarithmic in n. -/
def setupExponent (mode : Setting) (H : Nat) :=
  match mode with
  | .batch => Nat.sqrt (2*H)
  | .middle => H.sqrt + (H.sqrt+1)/2
  | .quick => H / logN H + logN H / 2
  | .wide s => 2*(H/wideLimit s H + wideLimit s H/2)

/-- Preprocessing factor, including dictionary work. -/
def setupFactor (mode : Setting) (n : Nat) :=
  let H := logN n
  (H+2)^8 * 2^(setupExponent mode H)

/-- Worst-case work factor for a single independent query. -/
def askFactor (mode : Setting) (n : Nat) :=
  let H := logN n
  match mode with
  | .batch => (H+2)^4 * 2^(Nat.sqrt (2*H))
  | .middle => (H+2)^4 * 2^(Nat.sqrt H)
  | .quick => (H+2)^5
  | .wide s => (H+2)^2 * (wideLimit s H+2)^2 * (logN H+2)

def multiplier (v : Nat) := 1024*(20 + 1050*v)

def latency : Setting → Nat → Nat
  | .wide s, H => wideLimit s H+2
  | _, H => H

def askUnits (mode : Setting) (n t : Nat) := (20+t) * latency mode (logN n)

variable {k : Gear} {H n : Nat} {mode : Setting}

theorem batch_knob (H : Nat) : (knob .batch H).inner ≤ (2*H).sqrt+1 := by
  let m := (2*H).sqrt+1
  have lim : 2*H < m*m := Nat.lt_succ_sqrt (2*H)
  have le : 2*(H/m) < m := by
    by_cases p : m ≤ 2*(H/m)
    · have a := Nat.mul_le_mul_left m p
      rw [show m*(2*(H/m)) = 2*(m*(H/m)) by ac_rfl] at a
      have := Nat.mul_div_le H m
      omega
    omega
  change H/m + m/2 + 1 ≤ m
  omega

theorem exponent_covers (mode : Setting) (H : Nat) :
    (knob mode H).inner + (knob mode H).span + radixBits mode H ≤ setupExponent mode H + 3 := by
  cases mode
  · exact Nat.succ_le_succ (Nat.succ_le_succ (batch_knob H))
  · have a := (Nat.div_lt_iff_lt_mul (Nat.succ_pos H.sqrt) (k := H.sqrt+1)).mpr
      (Nat.lt_succ_sqrt H)
    change H/(H.sqrt+1)+(H.sqrt+1)/2+1+1+1 ≤ H.sqrt+(H.sqrt+1)/2+3
    omega
  · exact Nat.le_refl _
  · simp only [knob,initialSize,target,setupExponent,fanWidth,radixBits]
    rename_i s
    have := wideTwo s H
    omega

theorem scale_rough (H : Nat) (k : Gear) :
    scaleRate H k * H ≤ 128 * ((H+2)^8 * width (k.inner+k.span)) := by
  apply Nat.le_trans (Nat.mul_le_mul_left (scaleRate H k) (by omega : H ≤ H+2))
  unfold scaleRate workRate workUnit logarithmSquare width
  rw [Nat.pow_succ 2 k.inner,Nat.pow_add 2 k.inner k.span,show 128 = 64*2 by decide]
  apply Nat.le_of_eq
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

theorem query_base (H : Nat) (k : Gear) :
    queryRate H k * H ≤ 512 * ((H+2)^3 * (H/k.span+1) * width (level k.inner H)) := by
  have p := Nat.mul_le_mul_left (H/k.span+1) (price_bound H k.inner H)
  apply Nat.le_trans (Nat.mul_le_mul p (by omega : H ≤ H+2))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (by decide : 64 ≤ 512))
  unfold logarithmSquare
  apply Nat.le_of_eq
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

theorem query_rough (H : Nat) (k : Gear) :
    queryRate H k * H ≤ 512 * ((H+2)^4 * width (level k.inner H)) :=
  Nat.le_trans (query_base ..) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (by rw [Nat.pow_succ (H+2) 3]; exact Nat.mul_le_mul_left _ (group_number H k))))

theorem scale_charge (h : k = knob mode (logN n)) :
    scaleRate (logN n) k * logN n * fanout mode n ≤ 1024*setupFactor mode n := by
  subst k
  let H := logN n
  apply Nat.le_trans (Nat.mul_le_mul_right _ (scale_rough ..))
  rw [Nat.mul_assoc 128,Nat.mul_assoc ((logN n+2)^8)]
  unfold fanout width
  rw [←Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (width_mono (exponent_covers mode H))))
  change 128*((H+2)^8 * 2^(setupExponent mode H+3)) ≤ 1024*((H+2)^8 * 2^(setupExponent mode H))
  rw [Nat.pow_add 2,show 1024 = 128*(2^3) by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem narrow_level {l : Nat} (le : l + 1 ≤ logN H) : width l ≤ H+2 := by
  unfold logN at le
  have b := width_mono (by omega : l ≤ (H+1).log2)
  exact Nat.le_trans b (Nat.le_trans (Nat.log2_self_le (by omega : H+1 ≠ 0)) (Nat.le_succ _))

theorem wide_groups (s : Schedule) (H : Nat) :
    H/(knob (.wide s) H).span+1 ≤ 2*(wideLimit s H+2) := by
  let m := wideLimit s H
  have p : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 2) (wideTwo s _)
  have b := Nat.lt_mul_div_succ H p
  have a := Nat.mul_le_mul_left m (show H/m+1 ≤ 2*(initialSize H m/2+1) by
    unfold initialSize
    omega)
  rw [←Nat.mul_assoc,Nat.mul_comm m 2] at a
  have t : H/(initialSize H m/2+1) < 2*m :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (Nat.lt_of_lt_of_le b a)
  change H/(initialSize H m/2+1)+1 ≤ 2*(m+2)
  omega

theorem wide_rate (s : Schedule) (H : Nat) (pos : 0 < H) :
    queryRate H (knob (.wide s) H) * (wideLimit s H+2) ≤
    512 * ((H+2)^2 * (wideLimit s H+2)^2 * (logN H+2)) := by
  have b := narrow_level (H := logN H) (Nat.le_trans (knob_levels (.wide s) pos) (wideUpper s H))
  have p := Nat.le_trans (price_bound H (knob (.wide s) H).inner H)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b))
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (wide_groups s H) p))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (by decide : 2*64 ≤ 512))
  unfold logarithmSquare
  simp only [Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

theorem query_charge (h : k = knob mode (logN n)) :
    queryRate (logN n) k * latency mode (logN n) ≤ 1024*askFactor mode n := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (by decide : 512 ≤ 1024))
  subst k
  let H := logN n
  have le := knob_levels mode (log_positive n)
  cases mode
  · exact Nat.le_trans (query_rough ..) (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left ((H+2)^4) (width_mono (Nat.le_of_succ_le_succ le))))
  · exact Nat.le_trans (query_rough ..) (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left ((H+2)^4) (width_mono (Nat.le_of_succ_le_succ le))))
  · apply Nat.le_trans (query_rough ..)
    apply Nat.mul_le_mul_left
    change _ ≤ (H+2)^5
    rw [Nat.pow_succ (H+2) 4]
    exact Nat.mul_le_mul_left _ (narrow_level le)
  · exact wide_rate _ H (log_positive n)

end RangeLIS

namespace RangeLIS
variable {k : Gear} {n v j m : Nat} {mode : Setting}

theorem raw_charge (h : k = knob mode (logN n))
    (bound : j ≤ (1050*((n+1)*scaleRate (logN n) k))*v) :
    charge n j * fanout mode n ≤ multiplier v * (n+1)*setupFactor mode n := by
  let base := 20+1050*v
  have one : 1 ≤ scaleRate (logN n) k := by have := rate_long (logN n) k; omega
  have p := Nat.le_mul_of_pos_right (n+1) one
  rw [show 1050*((n+1)*scaleRate (logN n) k)*v =
      1050*v*((n+1)*scaleRate (logN n) k) by ac_rfl] at bound
  have linear : 20*(n+1)+j ≤ base*((n+1)*scaleRate (logN n) k) := by
    unfold base; rw [Nat.add_mul]; omega
  unfold charge
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ linear))
  simp only [Nat.mul_assoc]
  rw [←Nat.mul_assoc (scaleRate ..),←Nat.mul_assoc base]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (scale_charge h))
  exact Nat.le_of_eq (by unfold multiplier base; ac_rfl)

theorem batch_charge (h : k = knob .batch (logN n)) (len : m ≤ n)
    (cost : j ≤ (allCost (logN n) k n m+1)*v) :
    charge n j * fanout .batch n ≤ multiplier v*(n+1)*setupFactor .batch n :=
  raw_charge h (Nat.le_trans cost (Nat.mul_le_mul_right _ (batch_total len k)))

theorem setup_charge (h : k = knob mode (logN n))
    (cost : j ≤ (prepareSteps (logN n) k n+1)*v) :
    charge n j * fanout mode n ≤ multiplier v*(n+1)*setupFactor mode n :=
  raw_charge h (Nat.le_trans cost (Nat.mul_le_mul_right _
    (Nat.le_trans (prepare_total n k) (Nat.mul_le_mul_right _ (by decide : 1020 ≤ 1050)))))

theorem ask_charge (h : k = knob mode (logN n))
    (cost : j ≤ (perAsk (logN n) k+1)*v) :
    askUnits mode n j ≤ multiplier v*askFactor mode n := by
  let base := 20+1050*v
  have a := Nat.le_trans cost (Nat.mul_le_mul_right v (ask_total (logN n) k))
  have one : 1 ≤ queryRate (logN n) k := by
    have := (query_lower (logN n) k).1
    have := logarithm_bound (logN n)
    omega
  rw [show 16*queryRate (logN n) k*v = 16*(v*queryRate (logN n) k) by ac_rfl] at a
  have le : 20+j ≤ base*queryRate (logN n) k := by
    unfold base
    rw [Nat.add_mul,Nat.mul_assoc 1050]
    omega
  unfold askUnits
  apply Nat.le_trans (Nat.mul_le_mul_right _ le)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (query_charge h))
  exact Nat.le_of_eq (by unfold multiplier base; ac_rfl)

theorem single_charge (h : k = knob mode (logN n))
    (cost : j ≤ (perAsk (logN n) k+1)*v) :
    charge n j * fanout mode n ≤ multiplier v*(n+1)*setupFactor mode n := by
  have a : queryRate (logN n) k ≤ scaleRate (logN n) k :=
    Nat.le_trans (query_lower _ _).2 (rate_long _ _).2.1
  exact raw_charge h (Nat.le_trans cost (Nat.mul_le_mul_right _ (Nat.le_trans (ask_total ..)
    (Nat.mul_le_mul (by decide : 16 ≤ 1050) (Nat.le_trans a (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))))))

theorem ask_le_setup (mode : Setting) (n : Nat) : askFactor mode n ≤ setupFactor mode n := by
  cases mode
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 8))
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 8))
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  · exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 8))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  · let H := logN n
    have a := log_below H
    have b := log_shrink (log_two (log_positive n))
    have x : logN H+2 ≤ (H+2)^2 := by
      have := Nat.mul_le_mul_right (H+2) (show 2 ≤ H+2 by omega)
      rw [Nat.pow_two]
      omega
    rename_i s
    have y : wideLimit s H+2 ≤ (H+2)^2 := Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (wideUpper s H) b) 2) x
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left ((H+2)^2) (Nat.pow_le_pow_left y 2)) x)
    rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2+2*2+2 ≤ 8))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

end RangeLIS

/-! Convert the explicit factors into bounds arbitrarily close to
linear time with each fixed program. The constants need no limit theory. -/

namespace RangeLIS

theorem log_square (H : Nat) (p : 0 < H) : logN H * logN H ≤ 16*H := by
  have a := Nat.mul_le_mul (Nat.le_succ (logN H)) (Nat.le_succ (logN H))
  have e : logN H * logN H ≤ 4*width (logN H) := Nat.le_trans a (square_fit _)
  have := log_small H
  omega

theorem scaled_log (H d : Nat) (p : 0 < H) :
    d * logN H ≤ H + 16 * (d*d) := by
  rcases Nat.le_total (16*d) (logN H) with le|le
  · have := Nat.le_trans (Nat.mul_le_mul_right (logN H) le) (log_square H p)
    rw [Nat.mul_assoc] at this
    omega
  · have := Nat.mul_le_mul_left d le
    rw [show d*(16*d) = 16*(d*d) by ac_rfl] at this
    omega

theorem scaled_root (H d : Nat) : d * Nat.sqrt H ≤ H + d*d := by
  rcases Nat.le_total d (Nat.sqrt H) with le|le
  · have := Nat.le_trans (Nat.mul_le_mul_right H.sqrt le) (Nat.sqrt_le H)
    omega
  · have := Nat.mul_le_mul_left d le
    omega

/-- An inverse bound for the iterated logarithm. Used only for
subpower constants in the analysis, never by the program. -/
def tower : Nat → Nat
  | 0 => 4
  | d+1 => width (tower d)

theorem star_inverse {H d : Nat} (small : logStar H ≤ d) : H ≤ tower d := by
  induction d generalizing H with
  | zero =>
    by_cases lo : H < 4
    · rw [tower]; omega
    rw [star_high (by omega)] at small
    omega
  | succ d ih =>
    by_cases lo : H < 4
    · have a : 3 ≤ tower d := ih (H := 3) (by rw [star_low (by decide)]; omega)
      have b := width_mono a
      rw [tower]
      have : 4 ≤ width 3 := by decide
      omega
    rw [star_high (by omega)] at small
    have a := ih (H := logN H) (by omega)
    rw [tower]
    exact Nat.le_trans (Nat.le_succ H) (Nat.le_trans (Nat.le_of_lt (log_cover H)) (width_mono a))

def smallHeight (d : Nat) := width (width d) + tower (width (5*d))

theorem height_ceiling {H d : Nat} (h : wideLimit .star H < d) : H ≤ smallHeight d := by
  simp only [wideLimit] at h
  by_cases lo : logN (logN H) < d
  · have c := Nat.le_trans (Nat.le_succ (logN H))
      (Nat.le_trans (Nat.le_of_lt (log_cover (logN H))) (width_mono (Nat.le_of_lt lo)))
    have a := Nat.le_trans (Nat.le_succ H)
      (Nat.le_trans (Nat.le_of_lt (log_cover H)) (width_mono c))
    exact Nat.le_trans a (Nat.le_add_right ..)
  have le : logN (logStar H) ≤ 5*d := by omega
  have a := Nat.le_trans (Nat.le_succ (logStar H))
    (Nat.le_trans (Nat.le_of_lt (log_cover (logStar H))) (width_mono le))
  exact Nat.le_trans (star_inverse a) (Nat.le_add_left ..)

def baseSchedule : Setting → Schedule
  | .wide s => s
  | _ => .star

/-- A fixed cap, when present, is large enough for the desired power. -/
def Schedule.fits (s : Schedule) (q : Nat) := ∀ r, s = .limited r → q ≤ 2^(r+2)

theorem Schedule.grows.fits {s : Schedule} (ok : s.grows) (q : Nat) : s.fits q :=
  fun r h => (ok r h).elim

theorem Setting.grows.fits {m : Setting} (ok : m.grows) (q : Nat) : (baseSchedule m).fits q := by
  intro r h
  cases m with
  | wide s => exact (ok r (congrArg Setting.wide h)).elim
  | _ => cases h

theorem scaled_ratio (s : Schedule) (H d : Nat) (ok : s.fits d) :
    d * (H/wideLimit s H) ≤ H + d * smallHeight d := by
  let m := wideLimit s H
  by_cases le : d ≤ m
  · have := Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.mul_div_le H m)
    exact Nat.le_trans this (Nat.le_add_right ..)
  have a : H ≤ smallHeight d := by
    apply height_ceiling
    unfold m at le
    cases s with
    | limited r =>
      have := ok r rfl
      simp only [wideLimit] at le ⊢; omega
    | _ => simp only [wideLimit] at le ⊢; omega
  exact Nat.le_trans (Nat.mul_le_mul_left d (Nat.le_trans (Nat.div_le_self H m) a)) (Nat.le_add_left ..)

def allowance (d : Nat) := 16*((18*d)*(18*d)) + (4*d)*(4*d) + (4*d)*smallHeight (4*d)

def penalty (d : Nat) := 2*width (allowance d)

theorem exponent_bound (fast : Bool) (s : Schedule) (H d : Nat) (p : 0 < H) (ok : s.fits (4*d)) :
    (9*logN H + (if fast then 2*(H/wideLimit s H) else 2*H.sqrt))*d ≤ H + allowance d := by
  have l := scaled_log H (18*d) p
  rw [Nat.mul_assoc 18,Nat.mul_comm d (logN H)] at l
  have a := scaled_root H (4*d)
  rw [Nat.mul_assoc 4,Nat.mul_comm d H.sqrt] at a
  have b := scaled_ratio s H (4*d) ok
  rw [Nat.mul_assoc 4,Nat.mul_comm d (H/wideLimit s H)] at b
  unfold allowance
  rw [Nat.add_mul,Nat.mul_assoc]
  cases fast
  · simp only [Bool.false_eq_true,ite_false,Nat.mul_assoc]
    simp only [Nat.mul_assoc] at l a b
    omega
  · simp only [ite_true,Nat.mul_assoc]
    simp only [Nat.mul_assoc] at l a b
    omega

def largeMode : Setting → Bool
  | .quick | .wide _ => true
  | _ => false

theorem scaled_exponent (mode : Setting) (H : Nat) (pos : 0 < H) :
    setupExponent mode H ≤ logN H + (if largeMode mode then 2*(H/wideLimit (baseSchedule mode) H) else 2*H.sqrt) := by
  have := log_positive H
  cases mode
  · have sq := Nat.sqrt_le (2*H)
    have small : H < (H.sqrt+1)*(H.sqrt+1) := Nat.lt_succ_sqrt H
    have le : (2*H).sqrt < 2*(H.sqrt+1) := by
      by_cases e : 2*(H.sqrt+1) ≤ (2*H).sqrt
      · have a := Nat.mul_le_mul e e
        rw [show 2*(H.sqrt+1)*(2*(H.sqrt+1)) = 4*((H.sqrt+1)*(H.sqrt+1)) by
              rw [show 4 = 2*2 by decide]; ac_rfl] at a
        omega
      omega
    change (2*H).sqrt ≤ logN H + 2*H.sqrt
    omega
  · change H.sqrt+(H.sqrt+1)/2 ≤ logN H + 2*H.sqrt
    omega
  · have le : H/logN H ≤ H/wideLimit .star H :=
      Nat.div_le_div_left (Nat.le_trans (wideUpper .star H) (log_shrink (log_two pos)))
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) (wideTwo .star _))
    change H/logN H + logN H/2 ≤ logN H + 2*(H/wideLimit .star H)
    omega
  · rename_i s
    have := Nat.le_trans (wideUpper s H) (log_shrink (log_two pos))
    change 2*(H/wideLimit s H+wideLimit s H/2) ≤ logN H + 2*(H/wideLimit s H)
    omega

theorem factor_power (mode : Setting) (n : Nat) :
    setupFactor mode n ≤ width (9*logN (logN n) +
      (if largeMode mode then 2*(logN n / wideLimit (baseSchedule mode) (logN n)) else 2*(logN n).sqrt)) := by
  let H := logN n
  have h : (H+2)^8 ≤ 2^(8*logN H) := by
    rw [Nat.mul_comm 8,Nat.pow_mul]
    exact Nat.pow_le_pow_left (log_cover H) 8
  have a := Nat.mul_le_mul_right (2^(setupExponent mode H)) h
  rw [←Nat.pow_add] at a
  apply Nat.le_trans a
  have b := scaled_exponent mode H (log_positive n)
  unfold width H at *
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem overhead_subpower (mode : Setting) (n d : Nat) (ok : (baseSchedule mode).fits (4*d)) :
    setupFactor mode n ^ d ≤ penalty d * (n+1) := by
  apply Nat.le_trans (Nat.pow_le_pow_left (factor_power mode n) d)
  rw [width,←Nat.pow_mul]
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide) (exponent_bound (largeMode mode) _ _ d (log_positive _) ok))
  rw [Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_right (width (allowance d)) (log_small n))
  exact Nat.le_of_eq (by unfold penalty; ac_rfl)

theorem total_subpower {mode : Setting} {n C t : Nat} (h : t ≤ C*(n+1)*setupFactor mode n) (d : Nat) (ok : mode.grows) :
    t^d ≤ (C^d*penalty d)*(n+1)^(d+1) := by
  apply Nat.le_trans (Nat.pow_le_pow_left h d)
  rw [Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (overhead_subpower mode n d (ok.fits _)))
  exact Nat.le_of_eq (by rw [Nat.pow_succ (n+1) d]; ac_rfl)

theorem query_subpower {mode : Setting} {n C t : Nat} (h : t ≤ C*askFactor mode n) (d : Nat) (ok : mode.grows) :
    t^d ≤ (C^d*penalty d)*(n+1) := by
  apply Nat.le_trans (Nat.pow_le_pow_left
    (Nat.le_trans h (Nat.mul_le_mul_left _ (ask_le_setup mode n))) d)
  rw [Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (overhead_subpower mode n d (ok.fits _))

end RangeLIS
