module

public import RangeLIS.Service
public import RangeLIS.FastBounds
public import RangeLIS.Address
public import RangeLIS.RecoveryCost
public import RangeLIS.Peak

@[expose] public section

namespace RangeLIS
open CPU

/-- One fixed word program returns all strict rectangle LIS lengths in
order. The input includes up to n legal closed rectangles. Charge the
cold run, including preprocessing, input, output, stack and arrays.
The total cost is (n+1)^(1+o(1)). For example d=4 gives exponent 5/4.
Both the program and the word-width offset are independent of d. -/
theorem range_lis :
    ∃ (p : Expr) (k C : Nat), 0 < C ∧ ∀ d : Nat, ∃ D : Nat, 0 < D ∧
      ∀ (n : Nat) (A : List Nat) (Q : List Rect),
        Permutation n A → Q.length ≤ n → (∀ q ∈ Q, Legal n q) →
        let w := bits k n
        let s := CPU.start (tape n A Q)
        (∃ z t j, Halts w p s z t j) ∧
        ∀ z t j, Halts w p s z t j →
          z = 0 ∧ t.tape = [] ∧
          (∃ ys : List Nat, t.out = ys.reverse ∧ ys.length = Q.length ∧
            ∀ (i : Nat) (q : Rect), Q[i]? = some q →
              ∃ a, ys[i]? = some a ∧ Exact (points A) q a) ∧
          Safe w p.mass p s j (cost p.mass n t.b.base j) ∧
          cost p.mass n t.b.base j < 2^w ∧
          cost p.mass n t.b.base j ≤ C*(n+1)*setupFactor .batch n ∧
          cost p.mass n t.b.base j ^ d ≤ D*(n+1)^(d+1) := by
  let p := batch allProgram
  let B := multiplier allProgram.nodes
  let k := CPU.offset (RAM.listing allProgram) p.mass B
  let C := overhead p.mass k * B
  have pos : 0 < C := Nat.mul_pos (overhead_pos ..) (by unfold B multiplier; omega)
  refine ⟨p,k,C,pos,?_⟩
  intro d
  refine ⟨C^d*penalty d+1,Nat.succ_pos _,?_⟩
  intro n A Q perm size leg
  obtain ⟨u,m,t,h,run,steps⟩ := all_execution perm leg
  have pay := batch_charge h size steps
  obtain ⟨fit,space⟩ := sized pay (RAM.listing allProgram) p.mass
  obtain ⟨s,base,empty,out,j,done,le⟩ := cold perm size leg fit (List.length_map _) run p
  refine ⟨⟨_,_,_,done.halts⟩,?_⟩
  intro z s' j' other
  obtain ⟨rfl,rfl,rfl⟩ := done.halts.unique other
  have small : j ≤ gas (bits k n) (64*(n+1)+t) :=
    Nat.le_trans le (Nat.le_trans (gas_mono _ (by omega)) (gas_depth fit.fmt.short _))
  have bound : cost p.mass n (fanout .batch n) (2*j-1) ≤ C*(n+1)*setupFactor .batch n := CPU.price pay small _
  have addr : cost p.mass n (fanout .batch n) (2*j-1) < 2^bits k n :=
    Nat.lt_of_le_of_lt (cost_mono _ _ _ (Nat.le_trans (Nat.sub_le ..) (Nat.mul_le_mul_left 2 small))) space
  refine ⟨rfl,empty,⟨Q.map (lenFor A),out,List.length_map _,?_⟩,
    done.halts.cold_safe perm size leg (by rwa [base]),by rwa [base],by rwa [base],?_⟩
  · intro i q hit
    exact ⟨lenFor A q,by rw [List.getElem?_map,hit]; rfl,exact_box (leg _ (List.mem_of_getElem? hit)) A⟩
  · rw [base]
    exact Nat.le_trans (total_subpower bound d (fun _ e => by cases e)) (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- Preprocessing receives the permutation with no queries. All
independent questions start on the same prepared state and supply
just four endpoints. Each answer fits one word. There is no limit on
the number of questions. The wide setting gives a squared logarithm
times iterated logarithms per question in the worst case. -/
theorem static_range_lis :
    ∀ mode : Setting, mode.grows → ∃ (pre ask : Expr) (k C : Nat) (reserve : Nat → Nat),
      0 < C ∧ ∀ d : Nat, ∃ D : Nat, 0 < D ∧
      ∀ (n : Nat) (A : List Nat), Permutation n A →
        IndexLaw pre ask (bits k n) n (reserve n) d
          (C*(n+1)*setupFactor mode n) (C*askFactor mode n)
          (D*(n+1)^(d+1)) (D*(n+1)) A := by
  intro mode ok
  let p := preWith mode
  let q := askWith mode
  let M := codeSize mode p q
  let L := RAM.listing (.fork p q)
  let B := multiplier p.nodes + multiplier q.nodes
  let k := CPU.offset L M B
  let C := overhead M k * B
  let calls := fun n => (perAsk (logN n) (knob mode (logN n))+1)*q.nodes
  let reserve := fun n => reserveSize mode k n (calls n)
  have pos : 0 < C := Nat.mul_pos (overhead_pos ..) (by unfold B multiplier; omega)
  refine ⟨prepare mode p q,ask p q,k,C,reserve,pos,?_⟩
  intro d
  refine ⟨C^d*penalty d+1,Nat.succ_pos _,?_⟩
  intro n A perm
  obtain ⟨g,m,t,tuned,run,steps,ready⟩ := index_execution mode perm
  subst g
  have pay := setup_charge (mode := mode) (n := n) rfl steps
  have joint := joint_cost pay (single_charge (mode := mode) (n := n) (v := q.nodes)
    rfl (Nat.le_refl (calls n)))
  have query := ask_charge (mode := mode) (n := n) (v := q.nodes) rfl (Nat.le_refl (calls n))
  obtain ⟨fit,space⟩ := sized joint L M
  apply service (mode := mode) (p := p) (q := q) (k := k) (u := calls n) (C := B)
    (F := setupFactor mode n) (G := askFactor mode n) perm (bits_bound k n) run ready fit space joint
  · exact Nat.le_trans query (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  · exact fun _ h => Nat.le_trans (total_subpower h d ok) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · exact fun _ h => Nat.le_trans (query_subpower h d ok) (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- A faster independent lookup using the captured witnesses.
Both schedules take (n+1)^(1+o(1)) setup. The star schedule
answers each query in O((H+2)(logStar H+1)) worst-case time
for H = logN n. Both bounds include dictionary work. -/
theorem accelerated_range_lis :
    ∀ sched : Schedule, sched.grows → ∃ (pre ask : Expr) (k C : Nat) (reserve : Nat → Nat),
      0 < C ∧ ∀ d : Nat, ∃ D : Nat, 0 < D ∧
      ∀ (n : Nat) (A : List Nat), Permutation n A →
        IndexLaw pre ask (bits k n) n (reserve n) d
          (C*(n+1)*swiftSetupFactor sched n) (C*swiftFactor sched n)
          (D*(n+1)^(d+1)) (D*(logN n+2)^(d+1)) A := by
  intro sched ok
  let mode := Setting.wide sched
  let p := Fast.swiftSetup sched
  let q := Fast.swiftAsk sched
  let M := codeSize mode p q
  let L := RAM.listing (.fork p q)
  let B := Fast.coefficient p.nodes + Fast.coefficient q.nodes
  let k := CPU.swiftOffset L M B
  let C := overhead M k * B
  let calls := fun n => (Fast.querySteps (logN n) (knob mode (logN n))+1)*q.nodes
  let reserve := fun n => reserveSize mode k n (calls n)
  have pos : 0 < C := Nat.mul_pos (overhead_pos ..) (by unfold B Fast.coefficient; omega)
  refine ⟨prepare mode p q,ask p q,k,C,reserve,pos,?_⟩
  intro d
  refine ⟨C^d*Fast.swiftPenalty d+1,Nat.succ_pos _,?_⟩
  intro n A perm
  obtain ⟨g,m,t,tuned,run,steps,ready⟩ := Fast.executions sched perm
  subst g
  have pay := Fast.fullBill (sched := sched) (n := n) rfl steps (Fast.setupProduct rfl (Fast.wideOK sched (log_positive n)))
  have joint := Fast.combine pay (Fast.fullBill (sched := sched) (n := n) (v := q.nodes) rfl (Nat.le_refl (calls n))
    (Fast.cheapQuery (sched := sched) (log_positive n) rfl n))
  have query := Fast.queryBill (sched := sched) (n := n) (v := q.nodes) rfl (Nat.le_refl (calls n))
  obtain ⟨fit,space⟩ := swiftSized joint L M
  apply service (mode := mode) (p := p) (q := q) (k := k) (u := calls n) (C := B)
    (F := swiftSetupFactor sched n) (G := swiftFactor sched n) perm (bits_bound k n) run ready fit space joint
  · exact Nat.le_trans query (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  · exact fun _ h => Nat.le_trans (Fast.buildGrowth h d ok) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · exact fun _ h => Nat.le_trans (Fast.askGrowth h d) (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem indexed (sched : Schedule) :
    ∃ (pre ask : Expr) (k C : Nat) (reserve : Nat → Nat),
      0 < C ∧
      (∀ c : Nat, ∃ N, ∀ n, N ≤ n → c*(C*packetFactor sched n) ≤ logN n) ∧
      ∀ d : Nat, sched.fits (4*(Blocks.growthScale*d)) → ∃ D : Nat, 0 < D ∧
      ∀ (n : Nat) (A : List Nat), Permutation n A →
        IndexLaw pre ask (packetBits k n) n (reserve n) d
          (C*(n+1)*packetSetupFactor sched n) (C*packetFactor sched n)
          (D*(n+1)^(d+1)) (D*(logN (logN n)+2)^(d+1)) A := by
  let mode := Setting.wide sched
  let p := Blocks.blockSetup sched
  let q := Blocks.blockAsk sched
  let M := codeSize mode p q
  let L := RAM.listing (.fork p q)
  let B := Blocks.runConstant p.nodes + Blocks.runConstant q.nodes
  let k := CPU.packetOffset L M B
  let C := overhead M (k+102) * B
  let calls := fun n => (Blocks.askTime (logN n) (Blocks.tuning sched (logN n))+1)*q.nodes
  let reserve := fun n => reserveSize mode (k+102*logN n) n (calls n)
  have pos : 0 < C := Nat.mul_pos (overhead_pos ..) (by unfold B Blocks.runConstant; omega)
  refine ⟨prepare mode p q,ask p q,k,C,reserve,pos,?_,?_⟩
  · intro c
    obtain ⟨N,z⟩ := Blocks.eventuallySmall sched (c*C)
    exact ⟨N,fun n le => by rw [←Nat.mul_assoc]; exact z n le⟩
  intro d ok
  let large := C^d*penalty (Blocks.growthScale*d)
  let small := C^d*Blocks.shortPenalty d
  refine ⟨large+small+1,Nat.succ_pos _,?_⟩
  intro n A perm
  obtain ⟨m,i,run,steps,ready⟩ := Blocks.executions sched perm
  have pay := Blocks.fullCost steps (Blocks.setupProduct sched rfl)
  have joint := Blocks.joint pay (Blocks.fullCost (n := n) (v := q.nodes)
    (Nat.le_refl (calls n)) (Blocks.reserveProduct sched (log_positive n) n))
  have query := Blocks.queryBill (sched := sched) (n := n) (v := q.nodes) (Nat.le_refl (calls n))
  obtain ⟨fit,space⟩ := packetSized joint L M
  apply service (mode := mode) (p := p) (q := q) (k := k+102*logN n) (K := k+102) (u := calls n)
    (C := B) (F := packetSetupFactor sched n) (G := packetFactor sched n)
    perm (packetWidth k n) run ready fit space joint
  · have extra : ∀ v, Blocks.askConstant v ≤ Blocks.runConstant v := by
      intro v; unfold Blocks.askConstant Blocks.runConstant; omega
    exact Nat.le_trans query (Nat.mul_le_mul_right _ (Nat.le_trans (extra _) (Nat.le_add_left ..)))
  · have le : large ≤ large+small+1 := by omega
    exact fun _ h => Nat.le_trans (Blocks.setupGrowth h d ok) (Nat.mul_le_mul_right _ le)
  · have le : small ≤ large+small+1 := by omega
    exact fun _ h => Nat.le_trans (Blocks.answerGrowth h d) (Nat.mul_le_mul_right _ le)

/-- Uniform near-linear preprocessing with a sublogarithmic
worst-case charge per question. In particular the star schedule
gives O(1 + logStar (logN n)), including memory restoration. -/
theorem packet_range_lis :
    ∀ sched : Schedule, sched.grows → ∃ (pre ask : Expr) (k C : Nat) (reserve : Nat → Nat),
      0 < C ∧
      (∀ c : Nat, ∃ N, ∀ n, N ≤ n → c*(C*packetFactor sched n) ≤ logN n) ∧
      ∀ d : Nat, ∃ D : Nat, 0 < D ∧
      ∀ (n : Nat) (A : List Nat), Permutation n A →
        IndexLaw pre ask (packetBits k n) n (reserve n) d
          (C*(n+1)*packetSetupFactor sched n) (C*packetFactor sched n)
          (D*(n+1)^(d+1)) (D*(logN (logN n)+2)^(d+1)) A := by
  intro sched grow
  obtain ⟨p,q,k,C,u,pos,low,e⟩ := indexed sched
  exact ⟨p,q,k,C,u,pos,low,fun d => e d (grow.fits _)⟩

/-- For every fixed positive d, a static index with constant
worst-case query time and O((n+1)^(1+1/d)) preprocessing and space.
The programs, constants and word-width offset may depend on d. -/
theorem constant_range_lis :
    ∀ d : Nat, 0 < d →
      ∃ (pre ask : Expr) (k C D : Nat) (reserve : Nat → Nat),
        0 < C ∧ 0 < D ∧ ∀ (n : Nat) (A : List Nat), Permutation n A →
          IndexLaw pre ask (packetBits k n) n (reserve n) d
            (D*(n+1)^2) C (D*(n+1)^(d+1)) (C^d) A := by
  intro d pd
  let m := 4*(Blocks.growthScale*d)
  let r := logN m
  let B := 2^(r+2)
  obtain ⟨p,q,k,c,u,pos,_,e⟩ := indexed (.limited r)
  have ok : (Schedule.limited r).fits m := by
    intro i eq
    cases eq
    exact Nat.le_trans (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) (log_cover m)))
      (width_mono (Nat.le_add_right ..))
  obtain ⟨D,dp,run⟩ := e d ok
  let C := c*((B+2)^5*2^B)
  have cp : 0 < C := Nat.mul_pos pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (by decide)))
  refine ⟨p,q,k,C,D,u,cp,dp,?_⟩
  intro n A perm
  have result := run n A perm
  refine ⟨result.1,?_⟩
  intro z t j halts
  obtain ⟨out,tape,clean,safe,space,_,pow,ask,_,query⟩ := result.2 z t j halts
  have limit : wideLimit (.limited r) (logN n) ≤ B := Nat.min_le_right ..
  have le : queryCost (u n) ≤ C := Nat.le_trans ask
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right limit 2) 5)
      (width_mono limit)))
  refine ⟨out,tape,clean,safe,space,?_,pow,le,Nat.pow_le_pow_left le _,query⟩
  have bound : D*(n+1)^(d+1) ≤ (D*(n+1)^2)^d := by
    rw [Nat.mul_pow,←Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
  exact Nat.le_of_not_lt (fun bad => Nat.not_lt_of_ge (Nat.le_trans pow bound)
    (Nat.pow_lt_pow_left bad (by omega)))

theorem reportIndex (sched : Schedule) :
    ∃ (pre ask : Expr) (k C : Nat) (reserve : Nat → Nat),
      0 < C ∧
      (∀ c : Nat, ∃ N, ∀ n, N ≤ n → c*(C*packetFactor sched n) ≤ logN n) ∧
      ∀ d : Nat, sched.fits (4*(Blocks.growthScale*d)) → ∃ D : Nat, 0 < D ∧
      ∀ (n : Nat) (A : List Nat), Permutation n A →
        ReportingLaw pre ask (packetBits k n) n (reserve n) d
          (C*(n+1)*packetSetupFactor sched n) (C*packetFactor sched n)
          (D*(n+1)^(d+1)) (D*(logN (logN n)+2)^(d+1)) A := by
  let mode := Setting.wide sched
  let p := Report.indexSetup sched
  let q := Report.recoverChain sched
  let M := reportSize mode p q
  let L := RAM.listing (.fork p q)
  let B := Blocks.runConstant (2*p.nodes) + Blocks.runConstant (4*q.nodes)
  let k := CPU.packetOffset L M B
  let C := overhead M (k+102) * B
  let calls := fun n => (Report.retrieveTime (logN n) (Blocks.tuning sched (logN n))+1)*q.nodes
  let reserve := fun n => reserveSize mode (k+102*logN n) n (calls n)
  have pos : 0 < C := Nat.mul_pos (overhead_pos ..) (by unfold B Blocks.runConstant; omega)
  refine ⟨prepare mode p q,sendAsk p q,k,C,reserve,pos,?_,?_⟩
  · intro c
    obtain ⟨N,z⟩ := Blocks.eventuallySmall sched (c*C)
    exact ⟨N,fun n le => by rw [←Nat.mul_assoc]; exact z n le⟩
  intro d ok
  let large := C^d*penalty (Blocks.growthScale*d)
  let small := C^d*Blocks.shortPenalty d
  refine ⟨large+small+1,Nat.succ_pos _,?_⟩
  intro n A perm
  obtain ⟨m,i,run,steps,ready⟩ := Report.reportingRuns sched perm
  have pay := Report.setupBill steps
  have joint := Blocks.joint pay (Blocks.fullCost (n := n) (v := 4*q.nodes)
    (Report.fourUnits (Nat.le_refl (calls n))) (Blocks.reserveProduct sched (log_positive n) n))
  have query := Blocks.queryBill (sched := sched) (n := n) (v := 4*q.nodes) (Report.fourUnits (Nat.le_refl (calls n)))
  obtain ⟨fit,space⟩ := packetSized joint L M
  apply reportingService (mode := mode) (p := p) (q := q) (k := k+102*logN n) (K := k+102) (u := calls n)
    (C := B) (F := packetSetupFactor sched n) (G := packetFactor sched n)
    perm (packetWidth k n) run ready fit space joint
  · have extra : ∀ v, Blocks.askConstant v ≤ Blocks.runConstant v := by
      intro v; unfold Blocks.askConstant Blocks.runConstant; omega
    exact Nat.le_trans query (Nat.mul_le_mul_right _ (Nat.le_trans (extra _) (Nat.le_add_left ..)))
  · have le : large ≤ large+small+1 := by omega
    exact fun _ h => Nat.le_trans (Blocks.setupGrowth h d ok) (Nat.mul_le_mul_right _ le)
  · have le : small ≤ large+small+1 := by omega
    exact fun _ h => Nat.le_trans (Blocks.answerGrowth h d) (Nat.mul_le_mul_right _ le)

/-- Emit one optimal chain, in addition to returning its length.
The star schedule gives worst-case time O(1 + logStar (logN n) + k)
for k emitted values, with uniform near-linear setup and space. -/
theorem reporting_range_lis :
    ∀ sched : Schedule, sched.grows → ∃ (pre ask : Expr) (k C : Nat) (reserve : Nat → Nat),
      0 < C ∧
      (∀ c : Nat, ∃ N, ∀ n, N ≤ n → c*(C*packetFactor sched n) ≤ logN n) ∧
      ∀ d : Nat, ∃ D : Nat, 0 < D ∧
      ∀ (n : Nat) (A : List Nat), Permutation n A →
        ReportingLaw pre ask (packetBits k n) n (reserve n) d
          (C*(n+1)*packetSetupFactor sched n) (C*packetFactor sched n)
          (D*(n+1)^(d+1)) (D*(logN (logN n)+2)^(d+1)) A := by
  intro sched grow
  obtain ⟨p,q,k,C,u,pos,low,e⟩ := reportIndex sched
  exact ⟨p,q,k,C,u,pos,low,fun d => e d (grow.fits _)⟩

/-- For each fixed positive d, O((n+1)^(1+1/d)) preprocessing
and space suffice for O(1+k) worst-case time to return the optimum
and emit its k values. The two programs may depend on d. -/
theorem output_linear_range_lis :
    ∀ d : Nat, 0 < d →
      ∃ (pre ask : Expr) (k C D : Nat) (reserve : Nat → Nat),
        0 < C ∧ 0 < D ∧ ∀ (n : Nat) (A : List Nat), Permutation n A →
          ReportingLaw pre ask (packetBits k n) n (reserve n) d
            (D*(n+1)^2) C (D*(n+1)^(d+1)) (C^d) A := by
  intro d pd
  let m := 4*(Blocks.growthScale*d)
  let r := logN m
  let B := 2^(r+2)
  obtain ⟨p,q,k,c,u,pos,_,e⟩ := reportIndex (.limited r)
  have ok : (Schedule.limited r).fits m := by
    intro i eq
    cases eq
    exact Nat.le_trans (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) (log_cover m)))
      (width_mono (Nat.le_add_right ..))
  obtain ⟨D,dp,run⟩ := e d ok
  let C := c*((B+2)^5*2^B)
  have cp : 0 < C := Nat.mul_pos pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (by decide)))
  refine ⟨p,q,k,C,D,u,cp,dp,?_⟩
  intro n A perm
  have result := run n A perm
  refine ⟨result.1,?_⟩
  intro z t j halts
  obtain ⟨out,tape,clean,safe,space,_,pow,ask,_,query⟩ := result.2 z t j halts
  have limit : wideLimit (.limited r) (logN n) ≤ B := Nat.min_le_right ..
  have le : queryCost (u n) ≤ C := Nat.le_trans ask
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right limit 2) 5)
      (width_mono limit)))
  refine ⟨out,tape,clean,safe,space,?_,pow,le,Nat.pow_le_pow_left le _,query⟩
  have bound : D*(n+1)^(d+1) ≤ (D*(n+1)^2)^d := by
    rw [Nat.mul_pow,←Nat.pow_mul]
    exact Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
  exact Nat.le_of_not_lt (fun bad => Nat.not_lt_of_ge (Nat.le_trans pow bound)
    (Nat.pow_lt_pow_left bad (by omega)))

/-- A fixed offline program with almost-linear total time and
O((n+1) log^3(n+2)) peak words. The worker computes the slab width,
then processes each chunk independently. The charge includes all
scans, rebuilding, calls and placement in the original order. -/
theorem range_lis_space :
    ∃ (p : Expr) (k C : Nat), 0 < C ∧ ∀ d : Nat, ∃ D : Nat, 0 < D ∧
      ∀ (n : Nat) (A : List Nat) (Q : List Rect),
        Permutation n A → Q.length ≤ n → (∀ q ∈ Q, Legal n q) →
        SweepLaw (bits k n) p n A Q
          (C*(n+1)*setupFactor .batch n) (C*(n+1)*(logN n+2)^3)
          d (D*(n+1)^(d+1)) := by
  obtain ⟨p,k,c,ready⟩ := Slab.machine
  refine ⟨p,k,Slab.constant c,Slab.positive _,?_⟩
  intro d
  refine ⟨Slab.constant c^d*penalty d+1,Nat.succ_pos _,?_⟩
  intro n A Q perm size leg
  exact Slab.sweep ready d perm size leg

end RangeLIS
