module

public import RangeLIS.Bounds

@[expose] public section

/-!
Address space, query reservation, restoration, and the public index contract.
-/

/-! Word size, static program accounting and a combined bound for
instructions, the stack, the input and output tapes and both arrays. -/

namespace RangeLIS.CPU

/-- A generous upper bound for the fixed code, also covering offsets
and literals. It is paid once on setup or in the cold batch. -/
def Expr.mass : Expr → Nat
  | .val i | .slot i => i+8
  | .one _ p => p.mass+8
  | .two _ p q | .bind p q | .scope p q => p.mass+q.mass+8
  | .test p q r => p.mass+q.mass+r.mass+8
  | _ => 8

/-- A fixed offset plus four times the logarithmic height. -/
def bits (k n : Nat) := 2*(k + 2*logN n + 4)

/-- One setup or batch pays for code, I/O and 32 words per transition.
Also reserve one auxiliary row of base words per possible record.
This pays for zero initialization and bounds simultaneous space. -/
def cost (code n base steps : Nat) := code + 32*(n+1+steps) + base*(n+1+steps)

/-- Each query uses the same initialized workspace. The charge covers
its transitions and the steps needed to undo all writes. -/
def queryCost (steps : Nat) := 32*(1+steps)

open RAM

variable {n k w t j C d M i B : Nat} {mode : Setting} {p : Code} {L : List Code}

theorem bits_bound (k n : Nat) :
    bits k n + 1 ≤ (2*k+13) * logN n := by
  have pos := log_positive n
  have := Nat.le_mul_of_pos_right k pos
  rw [bits,Nat.add_mul,Nat.mul_assoc]
  omega

theorem log_fit (n : Nat) : n+1 < 2^logN n := by
  rw [logN,Nat.add_comm 1]
  exact Nat.lt_log2_self

theorem double_power {m : Nat} (a : 4 ≤ m) : 2*m+1 ≤ 2^m := by
  induction a with
  | refl => decide
  | @step m lower ih =>
    rw [Nat.pow_succ]
    have h : 1 ≤ m := Nat.le_trans (by decide) lower
    omega

theorem scale_fit (S n : Nat) :
    (bits (logN S) n+1)*(S*(n+1)^2) < 2^bits (logN S) n := by
  let m := logN S + 2*logN n + 4
  have l : 2*m+1 ≤ 2^m := double_power (by unfold m; omega)
  have r : S*(n+1)^2 < 2^m := by
    have a := Nat.lt_trans (Nat.lt_succ_self S) (log_fit S)
    have b := Nat.pow_le_pow_left (Nat.le_of_lt (log_fit n)) 2
    rw [←Nat.pow_mul,Nat.mul_comm (logN n) 2] at b
    have c := Nat.mul_lt_mul_of_pos_right a (Nat.pow_pos (n := 2) (by omega : 0 < n+1))
    apply Nat.lt_of_lt_of_le c
    apply Nat.le_trans (Nat.mul_le_mul_left _ b)
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold m; omega)
  change (2*m+1)*(S*(n+1)^2) < 2^(2*m)
  rw [Nat.two_mul,Nat.pow_add]
  rw [Nat.two_mul] at l
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ l)
    (Nat.mul_lt_mul_of_pos_left r (Nat.pow_pos (by decide)))

/-! Keep the word-width constant modest. Only the first power is needed
for addressability. Avoid inserting the general subpower constant. -/

theorem log_growth (d : Nat) : 36*d ≤ width d + 180 := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases h : d < 5
    · omega
    by_cases h' : d = 5
    · subst d; decide
    have r : 64 ≤ width d := width_mono (by omega : 6 ≤ d)
    rw [width_next]; omega

theorem modest_ratio (sched : Schedule) (H : Nat) : 4*(H/wideLimit sched H) ≤ H+24 := by
  let J := wideLimit sched H
  have lo := wideLower sched H
  change 4*(H/J) ≤ H+24
  by_cases large : 4 ≤ J
  · have v := Nat.le_trans (Nat.mul_le_mul_right (H/J) large) (Nat.mul_div_le H J)
    omega
  have le : J = logN (logN H) := by have := wideUpper sched H; unfold J at *; omega
  have len := Nat.lt_of_lt_of_le (log_cover (logN H)) (width_mono (by omega : logN (logN H) ≤ 3))
  rw [show width 3=8 by decide] at len
  have size := Nat.lt_of_lt_of_le (log_cover H) (width_mono (by omega : logN H ≤ 6))
  rw [show width 6=64 by decide] at size
  by_cases lo : 3 ≤ J
  · have v := Nat.le_trans (Nat.mul_le_mul_right (H/J) lo) (Nat.mul_div_le H J)
    omega
  have len' := Nat.lt_of_lt_of_le (log_cover (logN H)) (width_mono (by omega : logN (logN H) ≤ 2))
  rw [show width 2=4 by decide] at len'
  have size' := Nat.lt_of_lt_of_le (log_cover H) (width_mono (by omega : logN H ≤ 2))
  rw [show width 2=4 by decide] at size'
  have := Nat.div_le_self H J
  omega

theorem modest_exp (b : Bool) (sched : Schedule) (H : Nat) :
    9*logN H + (if b then 2*(H/wideLimit sched H) else 2*H.sqrt) ≤ H+63 := by
  have := log_growth (logN H)
  have := log_small H
  have := modest_ratio sched H
  have := scaled_root H 4
  split <;> omega

theorem uniform_factor (mode : Setting) (n : Nat) : setupFactor mode n ≤ 2^64*(n+1) := by
  apply Nat.le_trans (factor_power mode n)
  apply Nat.le_trans (width_mono (modest_exp (largeMode mode) (baseSchedule mode) (logN n)))
  rw [width,Nat.pow_add,Nat.pow_succ 2 63]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (log_small n))
  exact Nat.le_of_eq (by ac_rfl)

theorem polynomial {mode : Setting} (cost : charge n t * fanout mode n ≤ C * (n+1) * setupFactor mode n) :
    (20*(n+1)+t)*fanout mode n ≤ (C*2^64)*(n+1)^2 := by
  have h : 20*(n+1)+t ≤ charge n t := Nat.le_mul_of_pos_right _ (log_positive n)
  apply Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ h) cost)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (uniform_factor mode n))
  exact Nat.le_of_eq (by rw [Nat.pow_two]; ac_rfl)

def literal : Code → Nat
  | .op (.lit x) => x
  | _ => 0

def bookSize (L : List Code) := L.length + (L.map literal).sum

theorem book_literal (e : p ∈ L) : literal p ≤ bookSize L := by
  induction L with
  | nil => contradiction
  | cons a t ih =>
    simp only [bookSize,List.length_cons,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp e with rfl|u
    · omega
    · have := ih u; omega

theorem gas_eq (w i : Nat) : gas w i = (w+1)*(1024*i) := by
  unfold gas tick
  rw [show 1024=8*128 by decide]
  ac_rfl

theorem gas_charge {u a b : Nat} (x : a ≤ u) (small : b ≤ 4*u)
    (charged : j ≤ gas w b) : 64*(a+j) ≤ (w+1)*(300000*u) := by
  rw [gas_eq] at charged
  have le := Nat.mul_le_mul_left (w+1) (Nat.mul_le_mul_left 1024 small)
  have h := Nat.le_mul_of_pos_left u (show 0 < w+1 by omega)
  rw [show (w+1)*(1024*(4*u))=4096*((w+1)*u) by
    rw [show 4096=1024*4 by decide]; ac_rfl] at le
  rw [show (w+1)*(300000*u)=300000*((w+1)*u) by ac_rfl]
  omega

def scaleOf (L : List Code) (M C : Nat) :=
  bookSize L + M + 2000000 + 301000*C

theorem product_room (n : Nat) : limit n * limit n ≤ 1100000*(n+1)^2 := by
  unfold limit
  rw [show 1024*(n+1)*(1024*(n+1)) = (1024*1024)*((n+1)*(n+1)) by ac_rfl]
  rw [Nat.pow_two]
  exact Nat.mul_le_mul_right _ (by decide)

theorem base_ineq (pos : 0 < B) (poly : (20*(n+1)+t)*B ≤ C*(n+1)^2) (L : List Code) (M : Nat) :
    bookSize L+M+(limit n*limit n)+2*(limit n+(64*(n+1)+t)+1)+300000*((20*(n+1)+t)*B)
      ≤ scaleOf L M C*(n+1)^2 := by
  have nonzero : 1 ≤ (n+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  have src := Nat.le_mul_of_pos_right (bookSize L+M) nonzero
  have linear : n+1 ≤ (n+1)^2 := Nat.le_self_pow (by decide) _
  have hi := product_room n
  have cap : limit n = 1024*(n+1) := rfl
  have := Nat.le_mul_of_pos_right (20*(n+1)+t) pos
  rw [scaleOf,Nat.add_mul _ (301000*C),Nat.add_mul (bookSize L+M),Nat.mul_assoc 301000]
  omega

theorem large_ineq {S : Nat} (a :
    bookSize L+M+(limit n*limit n)+2*(limit n+(64*(n+1)+t)+1)+300000*((20*(n+1)+t)*B) ≤ S)
    (b : (w+1)*S < 2^w) :
    bookSize L+M+limit n*limit n+2*(limit n+(64*(n+1)+t)+1)+64*(n+1+gas w (64*(n+1)+t))*B < 2^w := by
  have bound := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (w+1) a) b
  have dyn := gas_charge (w := w) (by omega : n+1 ≤ 20*(n+1)+t)
    (by omega : 64*(n+1)+t ≤ 4*(20*(n+1)+t)) (Nat.le_refl (gas w (64*(n+1)+t)))
  rw [Nat.mul_add (w+1) _ (300000*((20*(n+1)+t)*B)),←Nat.mul_assoc 300000,
    ←Nat.mul_assoc (w+1) (300000*_)] at bound
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega : 0 < w+1))
    (Nat.mul_le_mul_right _ dyn)) bound

theorem fanout_two (mode : Setting) (n : Nat) : 2 ≤ fanout mode n :=
  width_mono (radixBits_bounds mode (logN n)).1

theorem pay_base (two : 2 ≤ B) {p : Nat} (le : p ≤ 2*j) :
    32*(n+1+p) + B*(n+1+p) ≤ 64*(n+1+j)*B := by
  have a := Nat.mul_le_mul_right (n+1+j) two
  have b := Nat.mul_le_mul_left B (show n+1+p ≤ 2*(n+1+j) by omega)
  rw [show B*(2*(n+1+j)) = 2*(B*(n+1+j)) by ac_rfl] at b
  rw [Nat.mul_assoc,Nat.mul_comm (n+1+j)]
  omega

theorem gas_depth (le : d ≤ w) (i : Nat) : gas d i ≤ gas w i := by
  rw [gas_eq,gas_eq]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ le)

theorem allocations (wide : 4 ≤ w) (fmt : Format w (plan mode w n)) (hi :
    bookSize L+M+limit n*limit n+2*(limit n+(64*(n+1)+t)+1)+64*(n+1+gas w (64*(n+1)+t))*fanout mode n < 2^w) :
    Allows mode w n L t ∧ cost M n (fanout mode n) (2*gas w (64*(n+1)+t)) < 2^w := by
  have s := Nat.le_mul_of_pos_right (64*(n+1+gas w (64*(n+1)+t))) (fanout_pos mode n)
  refine ⟨⟨fmt,⟨wide,by unfold limit; omega,by omega,?_,?_⟩,?_,?_⟩,?_⟩
  · unfold bookSize at hi; omega
  · intro o h
    have lit := book_literal h.mem
    have small : literal (.op o) < 2^w := by omega
    cases o <;> first | exact True.intro | exact small
  · unfold Room; omega
  · exact Nat.lt_of_le_of_lt (gas_depth fmt.short _) (by omega)
  · have := pay_base (n := n) (fanout_two mode n) (Nat.le_refl (2*gas w (64*(n+1)+t)))
    unfold cost
    omega

theorem allocation (poly : (20*(n+1)+t)*fanout mode n ≤ C*(n+1)^2) (L : List Code) (M : Nat) :
    let w := bits (logN (scaleOf L M C)) n
    Allows mode w n L t ∧ cost M n (fanout mode n) (2*gas w (64*(n+1)+t)) < 2^w :=
  allocations (by unfold bits; omega) (plan_ok mode (by unfold bits; omega))
    (large_ineq (base_ineq (fanout_pos ..) poly L M) (scale_fit _ _))

end RangeLIS.CPU

/-! Transfer the bounds on source steps to the program whose input
and output consist only of the required numbers. -/

namespace RangeLIS.CPU
open RAM

def overhead (M k : Nat) := M + 1200000*(2*k+13)

def offset (L : List Code) (M C : Nat) := logN (scaleOf L M (C*2^64))

variable {n i j k M C t u : Nat} {L : List Code} {mode : Setting}

theorem overhead_pos (M k : Nat) : 0 < overhead M k := by unfold overhead; omega

theorem cost_mono (M n B : Nat) (h : i ≤ j) : cost M n B i ≤ cost M n B j :=
  Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

theorem sized (a : charge n t * fanout mode n ≤ C*(n+1)*setupFactor mode n) (L : List Code) (M : Nat) :
    let w := bits (offset L M C) n
    Allows mode w n L t ∧ cost M n (fanout mode n) (2*gas w (64*(n+1)+t)) < 2^w :=
  allocation (polynomial a) L M

theorem cost_bound (mode : Setting) (M : Nat) {K : Nat}
    (linear : bits k n+1 ≤ (2*K+13)*logN n)
    (bound : j ≤ gas (bits k n) (64*(n+1)+t)) :
    cost M n (fanout mode n) (2*j-1) ≤ overhead M K * (charge n t * fanout mode n) := by
  have a := gas_charge (by omega : n+1 ≤ 20*(n+1)+t) (by omega) bound
  have b : 1 ≤ charge n t * fanout mode n :=
    Nat.mul_pos (Nat.mul_pos (by omega) (log_positive n)) (fanout_pos ..)
  rw [overhead,Nat.add_mul,cost,Nat.add_assoc]
  apply Nat.add_le_add (Nat.le_mul_of_pos_right _ b)
  apply Nat.le_trans (pay_base (fanout_two mode n) (Nat.sub_le (2*j) 1))
  rw [←Nat.mul_assoc _ (charge n t)]
  apply Nat.mul_le_mul_right
  apply Nat.le_trans a
  apply Nat.le_trans (Nat.mul_le_mul linear (Nat.mul_le_mul_right _ (by decide : 300000 ≤ 1200000)))
  exact Nat.le_of_eq (by unfold charge; ac_rfl)

theorem rate_short (mode : Setting) (H : Nat) :
    H ≤ 2*latency mode H*radixBits mode H := by
  cases mode with
  | wide s =>
    let m := wideLimit s H
    have a := Nat.lt_mul_div_succ H (show 0 < m from Nat.lt_of_lt_of_le (by decide : 0 < 2) (wideTwo s _))
    have b := Nat.mul_le_mul (by omega : m ≤ m+2) (show H/m+1 ≤ 2*(H/m/2+1) by omega)
    exact Nat.le_trans (Nat.le_of_lt a) (Nat.le_trans b (Nat.le_of_eq
      (by change (m+2)*(2*(H/m/2+1))=2*(m+2)*(H/m/2+1); ac_rfl)))
  | _ => simp only [latency,radixBits]; omega

theorem rate_positive (mode : Setting) (n : Nat) : 0 < latency mode (logN n) := by
  cases mode <;> simp only [latency] <;> first | exact log_positive _ | omega

theorem latency_bound (mode : Setting) (k n : Nat) {K : Nat}
    (linear : bits k n+1 ≤ (2*K+13)*logN n) :
    (plan mode (bits k n) n).depth+1 ≤ 4*(2*K+13)*latency mode (logN n) := by
  let H := logN n
  let e := radixBits mode H
  let m := latency mode H
  have hi := Nat.le_trans linear (Nat.mul_le_mul_left (2*K+13) (rate_short mode H))
  rw [show (2*K+13)*(2*latency mode H*radixBits mode H) = (2*((2*K+13)*m))*e by
    unfold e m; ac_rfl] at hi
  have pos : 0 < e := (radixBits_bounds mode H).1
  have a : (bits k n-1)/e < 2*((2*K+13)*m) :=
    (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have b : 0 < (2*K+13)*m := Nat.mul_pos (by omega) (rate_positive mode n)
  change (bits k n-1)/e+1+1 ≤ 4*(2*K+13)*m
  rw [Nat.mul_assoc 4]
  omega

theorem query_bound (M : Nat) {K : Nat} (linear : bits k n+1 ≤ (2*K+13)*logN n)
    (bound : j ≤ gas (plan mode (bits k n) n).depth (20+t)) :
    queryCost (2*j-1) ≤ overhead M K * askUnits mode n t := by
  have a := gas_charge (by omega : 1 ≤ 20+t) (by omega) bound
  rw [overhead,Nat.add_mul]
  apply Nat.le_trans _ (Nat.le_add_left ..)
  apply Nat.le_trans (by unfold queryCost; omega : queryCost (2*j-1) ≤ 64*(1+j))
  apply Nat.le_trans (Nat.le_trans a (Nat.mul_le_mul_right _ (latency_bound mode k n linear)))
  exact Nat.le_of_eq (by unfold askUnits; rw [show 1200000=4*300000 by decide]; ac_rfl)

theorem price (h : charge n t * fanout mode n ≤ C*(n+1)*setupFactor mode n)
    (bound : j ≤ gas (bits k n) (64*(n+1)+t)) (M : Nat) :
    cost M n (fanout mode n) (2*j-1) ≤ (overhead M k*C)*(n+1)*setupFactor mode n := by
  apply Nat.le_trans (cost_bound mode M (bits_bound k n) bound)
  rw [Nat.mul_assoc (overhead M k) C,Nat.mul_assoc (overhead M k)]
  exact Nat.mul_le_mul_left _ h

theorem joint_cost (pre : charge n t * fanout mode n ≤ C*(n+1)*setupFactor mode n)
    (ask : charge n u * fanout mode n ≤ M*(n+1)*setupFactor mode n) :
    charge n (t+u) * fanout mode n ≤ (C+M)*(n+1)*setupFactor mode n := by
  rw [Nat.add_mul C,Nat.add_mul (C*(n+1))]
  apply Nat.le_trans _ (Nat.add_le_add pre ask)
  unfold charge
  rw [←Nat.add_mul,←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end RangeLIS.CPU

/-! Apply the general memory invariants to both interfaces. -/

namespace RangeLIS.CPU

variable {w n code x y i j : Nat} {p q : Expr} {t u : State} {A : List Nat}
  {Q : List Rect} {r : Rect}

def immediate : Expr → Nat
  | .val x | .slot x => x
  | _ => 0

/-- The source budget pays eight words per code location and
dominates the sum of all literal values and stack offsets. -/
theorem text_budget (p : Expr) :
    8*(text p).length + ((text p).map immediate).sum = p.mass := by
  induction p <;> simp only [text,immediate,Expr.mass,List.length_cons,List.length_append,
    List.map_cons,List.map_append,List.sum_cons,List.sum_append,List.length_nil,List.map_nil,
    List.sum_nil] <;> omega

theorem fits_rect (leg : Legal n r) (lim : n < 2^w) : Fits w (rectWords r) := by
  intro x hx
  unfold Legal at leg
  simp [rectWords] at hx
  omega

theorem input_length (perm : Permutation n A) (Q : List Rect) :
    (tape n A Q).length = n + 4*Q.length + 2 := by
  have h : (Q.flatMap rectWords).length = 4*Q.length := by
    induction Q <;> simp [*] <;> simp [rectWords] at * <;> omega
  simp only [tape,List.length_cons,List.length_append,perm.size,h]

theorem start_valid (perm : Permutation n A) (size : Q.length ≤ n) (leg : ∀ r ∈ Q, Legal n r)
    (lim : n < 2^w) : (start (tape n A Q)).Valid w := by
  refine ⟨valid_empty w,valid_board w,fun _ => Nat.pow_pos (by decide),?_,by intro x h; contradiction⟩
  apply Fits.cons lim
  apply Fits.cons (Nat.lt_of_le_of_lt size lim)
  intro x hx
  rcases List.mem_append.mp hx with a|b
  · exact Nat.lt_of_le_of_lt (perm.bounded _ a).2 lim
  · obtain ⟨r,mem,hit⟩ := List.mem_flatMap.mp b
    exact fits_rect (leg _ mem) lim _ hit

theorem Halts.cold_safe (run : Halts w p (start (tape n A Q)) x t j)
    (perm : Permutation n A) (size : Q.length ≤ n) (leg : ∀ r ∈ Q, Legal n r)
    (cap : cost code n t.b.base j < 2^w) :
    Safe w code p (start (tape n A Q)) j (cost code n t.b.base j) := by
  apply run.safe (start_valid perm size leg (by unfold cost at cap; omega))
  have := Nat.mul_le_mul_left t.b.base (by omega : 0+j ≤ n+1+j)
  simp only [boot,start,storage,Pool.empty,Board.empty,Pages.empty,List.length_nil,input_length perm,cost]
  omega

theorem Halts.query_safe (run : Halts w q {t with tape := rectWords r} y u i)
    (perm : Permutation n A) (leg : Legal n r)
    (pre : Halts w p (start (tape n A [])) x t j) (cap : cost code n u.b.base (j+i) < 2^w) :
    Safe w code q {t with tape := rectWords r} i (cost code n u.b.base (j+i)) := by
  have lim : n < 2^w := by unfold cost at cap; omega
  obtain ⟨v,rows,usage⟩ := pre.valid (start_valid perm (Nat.zero_le n) (by intro r h; contradiction) lim)
  apply run.safe ⟨v.a,v.b,v.reg,fits_rect leg lim,v.out⟩
  change t.b.size ≤ 0+j at rows
  have := Nat.mul_le_mul_left u.b.base (by omega : t.b.size+i ≤ n+1+(j+i))
  simp only [boot,final,start,storage,Pool.empty,Board.empty,Pages.empty,List.length_nil,rectWords,
    List.length_cons,cost] at *
  omega

end RangeLIS.CPU

namespace RangeLIS.CPU

variable {w x i j y M n : Nat} {p q : Expr} {a b : Pool} {s t r : State}
  {A : List Nat} {u : Rect}

/-! The edit count needed for recovery is computed by subtracting
the saved log frontier. It is available without traversing the log. -/

theorem Pages.undo_length (P : Pages) (j : Nat) :
    (P.undo j).log.length = P.log.length-j := by
  induction j generalizing P with
  | zero => rfl
  | succ j ih =>
    rw [Pages.undo,ih]
    rcases P with ⟨data,_|⟨⟨p,i,x⟩,xs⟩⟩ <;> simp [Pages.pop]

theorem Pages.undo_cut (P : Pages) (j : Nat) :
    P.undo (min j P.log.length) = P.undo j := by
  induction j generalizing P with
  | zero => simp
  | succ j ih =>
    rcases P with ⟨data,_|⟨⟨p,i,x⟩,xs⟩⟩
    · simp only [List.length_nil,Nat.min_zero,Pages.undo,Pages.pop]
      simpa only [List.length_nil,Nat.min_zero,Pages.undo] using ih ⟨data,[]⟩
    · rw [List.length_cons,Nat.succ_min_succ,Pages.undo,Pages.undo]
      exact ih (Pages.pop ⟨data,(p,i,x)::xs⟩)

theorem Pool.Valid.trim (v : a.Valid w) (k : a.Intact b) :
    b.trim a.size = a := by
  have key : (fun i => if i ≤ a.size then b.atAddr i else (0,0)) = a.atAddr := by
    funext i
    split
    · next le => exact (k.2 i le).symm
    · next gt => exact (v.unused i (by omega)).symm
  change Pool.mk a.size _ = _
  rw [key]

theorem restore_valid (v : s.Valid w) (h : s.Intact r i) (tape : s.tape = []) (out : s.out = []) :
    popCount (mark s) r ≤ i ∧ restore (mark s) r = s := by
  obtain ⟨m,le,eq⟩ := h.edits
  have c : popCount (mark s) r = min m r.b.pages.log.length := by
    change r.b.pages.log.length - s.b.pages.log.length = _
    rw [←eq,Pages.undo_length]
    omega
  refine ⟨by rw [c]; omega,?_⟩
  rw [restore,c,Pages.undo_cut,eq]
  simp only [mark,v.a.trim h.a,v.b.pool.trim h.b]
  cases s
  simp_all only

theorem Halts.recover (ok : Halts w q {s with tape := rectWords u} y r i)
    (safe : Safe w M q {s with tape := rectWords u} i j)
    (tape : s.tape = []) (out : s.out = []) :
    popCount (mark s) r ≤ i ∧ restore (mark s) r = s := by
  obtain ⟨c,h,v,_,_⟩ := safe 0 (Nat.zero_le _)
  cases h
  obtain ⟨c,h,_,k,_⟩ := safe i (Nat.le_refl _)
  unfold Halts at ok
  rw [ok] at h
  cases h
  have init := v.state
  have old : s.Valid w := ⟨init.a,init.b,init.reg,by rw [tape]; simp [Fits],init.out⟩
  exact restore_valid old ⟨k.a,k.b,k.base,k.rows,k.edits⟩ tape out

end RangeLIS.CPU

namespace RangeLIS
open CPU

/-- A fixed reserve bounds all question runs. It is a cost parameter
and is never an input to either program. Setup pays for all workspace
including the question reserve, before any endpoints are supplied.
The five registers and six counters in the mark suffice to restore
the exact initial state for the next question. -/
def IndexLaw (pre ask : Expr) (w n reserve d setupCap askCap setupPower askPower : Nat) (A : List Nat) :=
  let code := pre.mass + ask.mass
  let s := CPU.start (tape n A [])
  (∃ z t j, Halts w pre s z t j) ∧
  ∀ z t j, Halts w pre s z t j →
    let budget := cost code n t.b.base (j+reserve)
    z = 0 ∧ t.tape = [] ∧ t.out = [] ∧
    Safe w code pre s j budget ∧ budget < 2^w ∧
    budget ≤ setupCap ∧ budget ^ d ≤ setupPower ∧
    queryCost reserve ≤ askCap ∧ queryCost reserve ^ d ≤ askPower ∧
    ∀ q, Legal n q →
      let v := {t with tape := rectWords q}
      (∃ y r i, Halts w ask v y r i) ∧
      ∀ y r i, Halts w ask v y r i →
        Exact (points A) q y ∧ r.tape = [] ∧ r.out = [] ∧
        r.b.base = t.b.base ∧ Safe w code ask v i budget ∧ i ≤ reserve ∧
        popCount (mark t) r ≤ i ∧ restore (mark t) r = t

namespace CPU

variable {p q : Code} {n i j a b w M C k t u : Nat} {mode : Setting} {A : List Nat}
  {m : Cache} {L : List Code} {s : State} {e : Expr}

theorem Allows.smaller (h : Allows mode w n L j) (le : i ≤ j) : Allows mode w n L i :=
  ⟨h.fmt,h.cfg,h.room.more (by omega),
    Nat.lt_of_le_of_lt (gas_mono _ (by omega)) h.bank⟩

theorem Safe.larger (h : Safe w M e s j a) (le : a ≤ b) : Safe w M e s j b := by
  intro v hv
  obtain ⟨c,g,x,y,z,p⟩ := h v hv
  exact ⟨c,g,x,y,Nat.le_trans z le,p⟩

def reserveSize (mode : Setting) (k n t : Nat) :=
  2*gas (plan mode (bits k n) n).depth (20+t)-1

def codeSize (mode : Setting) (p q : Code) := (prepare mode p q).mass + (ask p q).mass

theorem service {d F G E J K : Nat} (perm : Permutation n A)
    (linear : bits k n+1 ≤ (2*K+13)*logN n)
    (first : Run (limit n) p p (input n A []) blank (.num 0) m t)
    (handle : ∀ a, Legal n a → ∃ r v, Run (limit n) q q (input n A [a]) m
      (.num (lenFor A a)) r v ∧ v ≤ u)
    (space : Allows mode (bits k n) n (RAM.listing (.fork p q)) (t+u))
    (addr : cost (codeSize mode p q) n (fanout mode n)
      (2*gas (bits k n) (64*(n+1)+(t+u))) < 2^bits k n)
    (joint : charge n (t+u) * fanout mode n ≤ C*(n+1)*F)
    (one : askUnits mode n u ≤ C*G)
    (big : ∀ x, x ≤ (overhead (codeSize mode p q) K*C)*(n+1)*F → x^d ≤ E)
    (small : ∀ x, x ≤ (overhead (codeSize mode p q) K*C)*G → x^d ≤ J) :
    IndexLaw (prepare mode p q) (ask p q) (bits k n) n (reserveSize mode k n u) d
      ((overhead (codeSize mode p q) K*C)*(n+1)*F) ((overhead (codeSize mode p q) K*C)*G) E J A := by
  let M := codeSize mode p q
  let w := bits k n
  let depth := (plan mode w n).depth
  let I := reserveSize mode k n u
  have l : I = 2*gas depth (20+u)-1 := rfl
  have fit := space.smaller (Nat.le_add_right ..)
  obtain ⟨s,hot,j,startup,le⟩ := prepare_run perm fit first (prepare mode p q)
  refine ⟨⟨_,_,_,startup.halts⟩,?_⟩
  intro z s' j' other
  obtain ⟨rfl,rfl,rfl⟩ := startup.halts.unique other
  have empty : s.tape = [] ∧ s.out = [] := by
    obtain ⟨_,_,_,_,_,e,_⟩ := hot
    simp only [extra,Prod.mk.injEq] at e
    exact e.2.2.2
  have base : s.b.base = fanout mode n := by
    obtain ⟨_,_,_,im,_⟩ := hot
    exact im.geom.base
  have summ : j+gas depth (20+u) ≤ gas w (64*(n+1)+(t+u)) := by
    apply Nat.le_trans (Nat.add_le_add le (Nat.le_refl _))
    rw [←gas_add]
    exact Nat.le_trans (gas_mono _ (by omega)) (gas_depth fit.fmt.short _)
  have join : 2*j-1+I ≤ 2*(j+gas depth (20+u))-1 := by omega
  have cap : cost M n s.b.base (2*j-1+I) < 2^w := by
    rw [base]
    exact Nat.lt_of_le_of_lt (cost_mono _ _ _ (Nat.le_trans join
      (Nat.le_trans (Nat.sub_le ..) (Nat.mul_le_mul_left 2 summ)))) addr
  have h : cost M n s.b.base (2*j-1+I) ≤ (overhead M K*C)*(n+1)*F := by
    rw [base]
    apply Nat.le_trans (cost_mono _ _ _ join)
    apply Nat.le_trans (cost_bound mode M linear summ)
    rw [Nat.mul_assoc (overhead M K) C,Nat.mul_assoc (overhead M K)]
    exact Nat.mul_le_mul_left _ joint
  have query : queryCost I ≤ (overhead M K*C)*G := by
    apply Nat.le_trans (query_bound M linear (Nat.le_refl (gas (plan mode (bits k n) n).depth (20+u))))
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ one
  have less := cost_mono M n s.b.base (Nat.le_add_right (2*j-1) I)
  have safe := startup.halts.cold_safe perm (Nat.zero_le n) (fun _ e => False.elim (List.not_mem_nil e))
    (Nat.lt_of_le_of_lt less cap)
  refine ⟨rfl,empty.1,empty.2,safe.larger less,cap,h,big _ h,query,small _ query,?_⟩
  intro a legal
  obtain ⟨m',v,call,work⟩ := handle a legal
  obtain ⟨r,rbase,used,out,i,answer,lim⟩ := ask_run
    (space.smaller (Nat.add_le_add_left work t)) hot legal call (ask p q)
  refine ⟨⟨_,_,_,answer.halts⟩,?_⟩
  intro y r' i' e
  obtain ⟨rfl,rfl,rfl⟩ := answer.halts.unique e
  have same := rbase.trans base.symm
  have time : 2*i-1 ≤ I := Nat.sub_le_sub_right (Nat.mul_le_mul_left 2
    (Nat.le_trans lim (gas_mono _ (Nat.add_le_add_left work 20)))) _
  have low := cost_mono M n s.b.base (Nat.add_le_add_left time (2*j-1))
  rw [←same] at low cap
  have valid := answer.halts.query_safe perm legal startup.halts (Nat.lt_of_le_of_lt low cap)
  have back := answer.halts.recover valid empty.1 empty.2
  rw [same] at low
  rw [same] at valid
  exact ⟨exact_box legal A,used,out,same,valid.larger low,time,back⟩

end CPU
end RangeLIS
