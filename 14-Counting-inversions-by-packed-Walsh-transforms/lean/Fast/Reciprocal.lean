module

public import Fast.Normalize

@[expose] public section
namespace Fast.Arith
open Inv Inv.RAM

/-- Target normalized divisor y * 2^z lies in the top half of the original word. -/
def shift (a : Inv.Scale) (y : ℕ) := a.w - lengthOf y
def norm (a : Inv.Scale) (y : ℕ) := y * 2^shift a y
def drop (a : Inv.Scale) := a.w - (bits a+1)
def gain (a : Inv.Scale) := P a - (a.w-1+bits a)
def top (a : Inv.Scale) (d : ℕ) := d / 2^drop a
def seedAt (a : Inv.Scale) (d : ℕ) := guess a (top a d - B a + 1) * 2^gain a
def refineRecip (a : Inv.Scale) (d r : ℕ) := (r * (2*F a-d*r))/F a
def approx (a : Inv.Scale) (d : ℕ) : ℕ → ℕ
  | 0 => seedAt a d
  | t+1 => refineRecip a d (approx a d t)

def Normal (a : Inv.Scale) (d : ℕ) := 2^(a.w-1) ≤ d ∧ d < 2^a.w

/-- The integer r underestimates F/d with relative error at most 2^(-e-1). -/
structure Accurate (a : Inv.Scale) (d e r : ℕ) : Prop where
  under : d*r ≤ F a
  error : (F a-d*r)*2^(e+1) ≤ F a

variable {a : Inv.Scale} {x y i j d r e : ℕ}

theorem normal_of (hy : 0 < y) (hb : y < 2^a.w) : Normal a (norm a y) := by
  have hl := len_le hb
  have hp : 0 < lengthOf y := by rw [len_pos hy]; omega
  constructor
  · have h := Nat.mul_le_mul_right (2^shift a y) (len_low hy)
    rw [← pow_add,show lengthOf y-1+shift a y=a.w-1 by unfold shift; omega] at h
    exact h
  have h := Nat.mul_lt_mul_of_pos_right (len_high y) (Nat.pow_pos (n:=shift a y)
    (show 0 < (2:ℕ) by decide))
  rw [← pow_add,show lengthOf y+shift a y=a.w by unfold shift; omega] at h
  exact h

theorem Normal.pos (h : Normal a d) : 0 < d := (Nat.pow_pos (by decide)).trans_le h.1

theorem Normal.interval (h : Normal a d) : B a ≤ top a d ∧ top a d < 2*B a := by
  have hp : 0 < 2^drop a := Nat.pow_pos (by decide)
  have eq : bits a+drop a=a.w-1 := by have := kw a; unfold drop; omega
  unfold top B
  rw [Nat.le_div_iff_mul_le hp,Nat.div_lt_iff_lt_mul hp,
    Nat.mul_assoc,← pow_add,eq,← pow_succ',Nat.sub_add_cancel (by have := wp a; omega)]
  exact h

theorem factor (a : Inv.Scale) : F a=B a*B a*2^drop a*2^gain a := by
  unfold F B
  rw [← pow_add,← pow_add,← pow_add]
  congr 1
  have := kw a
  unfold drop gain P
  omega

theorem coarse (h : Normal a d) :
    let q := guess a (top a d-B a+1)
    top a d*q ≤ B a*B a ∧ B a*B a ≤ top a d*q+3*B a ∧
    (top a d+1)*q ≤ B a*B a := by
  let q := guess a (top a d-B a+1)
  have h1 := h.interval.1
  have h2 := h.interval.2
  have hq : q = B a*B a/(top a d+1) := by
    rw [show q=guess a (top a d-B a+1) from rfl,guess,← add_assoc,Nat.add_sub_of_le h1]
  have hl : (top a d+1)*q ≤ B a*B a := hq.symm ▸ Nat.mul_div_le _ _
  have hu : B a*B a < (q+1)*(top a d+1) := by
    rw [hq]
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self _)
  have hm : q ≤ B a := guess_bound _ _
  refine ⟨(Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hl,?_,hl⟩
  change B a*B a ≤ top a d*q+3*B a
  rw [mul_comm (q+1),add_mul,mul_add,one_mul,mul_one] at hu
  omega

theorem seed_estimate (h : Normal a d) : Accurate a d (a.K+1) (seedAt a d) := by
  let t := top a d
  let q := guess a (t-B a+1)
  let c := 2^drop a
  let z := 2^gain a
  have hc : 0 < c := Nat.pow_pos (by decide)
  have hl : t*c ≤ d := by rw [mul_comm]; exact Nat.mul_div_le _ _
  have hu : d < (t+1)*c := (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self _)
  have hq := coarse h
  have ha : (t+1)*q ≤ B a*B a := hq.2.2
  have hb : B a*B a ≤ t*q+3*B a := hq.2.1
  constructor
  · change d*(q*z) ≤ _
    calc
      _ ≤ ((t+1)*c)*(q*z) := Nat.mul_le_mul_right _ hu.le
      _ = (t+1)*q*c*z := by ring
      _ ≤ _ := by rw [factor]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
  have hn : F a ≤ d*(q*z)+3*B a*c*z := by
    rw [factor]
    calc
      _ ≤ (t*q+3*B a)*c*z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
      _ = (t*c)*(q*z)+3*B a*c*z := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _
  have hw : 3*2^(a.K+1+1) ≤ B a := by
    rw [B,bits,show a.K+4=2+(a.K+1+1) by omega,pow_add (2:ℕ) 2]
    exact Nat.mul_le_mul_right _ (by decide)
  calc
    _ ≤ (3*B a*c*z)*2^(a.K+1+1) :=
      Nat.mul_le_mul_right _ (Nat.sub_le_iff_le_add'.mpr hn)
    _ = (3*2^(a.K+1+1))*B a*c*z := by ring
    _ ≤ _ := by
      rw [factor]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hw))


theorem refine_estimate (hd : Normal a d) (h : Accurate a d e r) (he : 2*e ≤ a.w) :
    Accurate a d (2*e) (refineRecip a d r) := by
  let s := F a
  let v := s-d*r
  let z := r*(2*s-d*r)
  have hp : 0 < s := fp a
  have hd1 : d*r ≤ s := h.under
  have hi : s*s = d*z+v*v := by
    have h1 : 2*s-d*r = s+v := by unfold v; omega
    have h2 : d*r+v = s := Nat.add_sub_of_le hd1
    calc
      _ = (d*r+v)*(d*r+v) := by rw [h2]
      _ = d*z+v*v := by unfold z; rw [h1,← h2]; ring
  have hr : d*(z/s)*s ≤ s*s := by
    rw [mul_assoc,mul_comm (z/s)]
    exact (Nat.mul_le_mul_left d (Nat.mul_div_le z s)).trans ((Nat.le_add_right (d*z) (v*v)).trans_eq hi.symm)
  have ha := Nat.le_of_mul_le_mul_right hr hp
  refine ⟨ha,?_⟩
  have eq : (s - d*(z/s))*s = v*v + d*(z%s) := by
    have hh : s*s = d*(z/s)*s+(v*v + d*(z%s)) := by
      calc
        _ = d*(s*(z/s)+z%s)+v*v := by rw [Nat.div_add_mod,hi]
        _ = _ := by ring
    rw [Nat.sub_mul,hh,Nat.add_sub_cancel_left]
  have hn : v*v*2^(e+1+ (e+1)) ≤ s*s := by
    rw [pow_add, mul_mul_mul_comm]
    exact Nat.mul_le_mul h.error h.error
  have hl : d*(z%s)*2^(e+1+(e+1)) ≤ s*s := by
    have hd' : d*2^(e+1+(e+1)) ≤ s := by
      apply (Nat.mul_le_mul_right _ hd.2.le).trans
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold P
      have := wp a
      omega
    rw [mul_right_comm]
    exact Nat.mul_le_mul hd' (Nat.mod_lt _ hp).le
  have ht : e+1+(e+1)=2*e+1+1 := by omega
  rw [ht,pow_succ] at hn hl
  apply Nat.le_of_mul_le_mul_right _ hp
  change (s-d*(z/s))*2^(2*e+1)*s ≤ s*s
  rw [mul_right_comm,eq,add_mul]
  rw [← mul_assoc] at hn hl
  omega

theorem four_steps (hd : Normal a d) : Accurate a d a.w (approx a d 4) := by
  have h0 := seed_estimate hd
  have h1 := refine_estimate hd h0 (by unfold Inv.Scale.w; omega)
  have h2 := refine_estimate hd h1 (by unfold Inv.Scale.w; omega)
  have h3 := refine_estimate hd h2 (by unfold Inv.Scale.w; omega)
  have h4 := refine_estimate hd h3 (by unfold Inv.Scale.w; omega)
  rw [show 2*(2*(2*(2*(a.K+1))))=a.w by unfold Inv.Scale.w; omega] at h4
  exact h4
end Fast.Arith
