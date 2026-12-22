module

public import RangeMode.Masks

@[expose] public section

/-! Finite storage and sparse-input sizes, including all 2^K masks.
Each mask is given the same stride, including those with no table. -/
namespace RangeMode.Packet
open Tensor Thin

def useCode (s : Nat) (cs : List Bool) : Bool := decide (s ≤ weight cs)

namespace Base

def stride (b : Base) (k s : Nat) := b.raw^k / (b.p / b.r)^s
def space (b : Base) (k s : Nat) := 2^k * b.stride k s
def volume (b : Base) (k s : Nat) := b.slice^k * b.r^s

theorem stride_bound {b : Base} {g : Nat} (p : b.p = g*b.r) (k s : Nat) :
    b.space k s * g^s ≤ 2^k * b.raw^k := by
  rw [space,stride,p,Nat.mul_div_cancel _ b.hr,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem split_raw {b : Base} {g : Nat} (p : b.p = g*b.r) :
    b.raw = g*b.coded ∧ b.slice = g*b.Z := by
  constructor
  · rw [raw,coded,p,Nat.mul_assoc]
  · rw [slice,Z,W,p,Nat.pow_succ',Nat.mul_assoc]

theorem factor_pos {b : Base} {g : Nat} (p : b.p = g*b.r) : 0 < g :=
  Nat.pos_of_ne_zero (fun he => (Nat.ne_of_gt b.hp) (by rw [p,he,Nat.zero_mul]))

theorem storage_exact {b : Base} {g : Nat} (p : b.p = g*b.r) (cs : List Bool) :
    dst (b.storage true cs) * g^weight cs = b.raw^cs.length := by
  induction cs with
  | nil => simp [storage,dst,weight]
  | cons c cs ih =>
    rw [List.length_cons,Nat.pow_succ',← ih]
    cases c with
    | false =>
      change b.raw * dst (b.storage true cs) * g^weight cs = _
      rw [Nat.mul_assoc]
    | true =>
      change b.coded * dst (b.storage true cs) * g^(weight cs+1) = _
      rw [Nat.pow_succ,(split_raw p).1]
      exact by ac_rfl

theorem fits_stride {b : Base} {g k s : Nat} {cs : List Bool} (p : b.p = g*b.r)
    (h : useCode s cs = true) (e : cs.length = k) :
    dst (b.storage true cs) ≤ b.stride k s := by
  have hg := factor_pos p
  have hs : s ≤ weight cs := of_decide_eq_true h
  rw [stride,p,Nat.mul_div_cancel _ b.hr,← e,Nat.le_div_iff_mul_le (Nat.pow_pos hg)]
  rw [← storage_exact p]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hg hs)

theorem raw_is_input (b : Base) (cs : List Bool) (x : VectorI) :
    run (b.storage false cs) x = x := by
  have h : b.storage false cs = List.replicate cs.length (eye b.raw) := by
    simp [storage,List.map_const']
  rw [h,run_eye]

theorem storage_src (b : Base) (cs : List Bool) (store : Bool) :
    src (b.storage store cs) = b.raw^cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,Nat.pow_succ',← ih]
    cases store <;> cases c <;> rfl

theorem storage_raw_dst (b : Base) (cs : List Bool) :
    dst (b.storage false cs) = b.raw^cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,Nat.pow_succ',← ih]
    cases c <;> rfl

theorem slice_ge {b : Base} (hp : b.r ≤ b.p) : b.Z ≤ b.slice := by
  rw [Z,slice,W,Nat.pow_succ']
  exact Nat.mul_le_mul_right _ hp

def spent (store : Bool) (cs : List Bool) := if store then 0 else weight cs

theorem post_size {b : Base} (hp : b.r ≤ b.p) {us : List Nat} {cs : List Bool}
    (e : cs.length = us.length) (store : Bool) :
    src (post (b.stages store us cs)) ≤ b.slice^us.length * b.r^(spent store cs) := by
  induction us generalizing cs with
  | nil => cases cs <;> simp_all [post,stages,src,spent,weight]
  | cons u us ih =>
    cases cs with
    | nil => simp at e
    | cons c cs =>
      have ht := ih (cs := cs) (by simpa using e)
      rw [List.length_cons,Nat.pow_succ']
      change (b.stage store u c).post.src * src (post (b.stages store us cs)) ≤ _
      apply Nat.le_trans (Nat.mul_le_mul_left _ ht)
      cases c with
      | false =>
        change b.slice * _ ≤ b.slice * _ * b.r^spent store cs
        exact Nat.le_of_eq (Nat.mul_assoc _ _ _).symm
      | true =>
        cases store with
        | true =>
          change b.Z * _ ≤ b.slice * _ * b.r^spent true cs
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (slice_ge hp)
        | false =>
          change b.raw * (b.slice^us.length * b.r^weight cs) ≤
            b.slice * _ * b.r^(weight cs+1)
          rw [Nat.pow_succ,← b.slice_size]
          exact Nat.le_of_eq (by ac_rfl)

theorem post_bound {b : Base} (hp : b.r ≤ b.p) {us : List Nat} {cs : List Bool}
    (e : cs.length = us.length) (s : Nat) :
    src (post (b.stages (useCode s cs) us cs)) ≤ b.volume us.length s := by
  apply Nat.le_trans (post_size hp e _)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right b.hr
  unfold spent useCode
  split <;> simp_all only [decide_eq_true_eq] <;> omega

theorem stage_count (b : Base) {us : List Nat} {cs : List Bool}
    (e : cs.length = us.length) (store : Bool) :
    (post (b.stages store us cs)).length = us.length := by
  simp [post,stages,e]

theorem code_read_size {b : Base} (hp : b.r ≤ b.p) (u : Nat) (store c : Bool) :
    (b.stage store u c).post.dst ≤ (b.stage store u c).post.src ∧
    (b.stage store u c).post.src ≤ b.raw := by
  have hs := slice_ge hp
  have hu : b.slice ≤ b.raw := by
    conv => rhs; rw [← b.slice_size]
    exact Nat.le_mul_of_pos_right _ b.hr
  cases store <;> cases c
  · exact ⟨hs,hu⟩
  · exact ⟨Nat.le_trans hs hu,Nat.le_refl _⟩
  · exact ⟨hs,hu⟩
  · exact ⟨Nat.le_refl _,Nat.le_trans hs hu⟩

end Base
end RangeMode.Packet
