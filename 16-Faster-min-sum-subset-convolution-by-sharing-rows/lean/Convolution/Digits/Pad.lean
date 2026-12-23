module

public import Convolution.Digits.All

@[expose] public section
set_option autoImplicit false

/-! Leading zero padding to a power-of-two number of digits. The
initial flag is zero even for negative inputs, since a common signed
bias is added to both arrays. -/

namespace MSSC.Heavy

def depth (d k : Nat) := bits (k/stride d+1)
def padded (d k : Nat) := 2^depth d k * stride d

theorem covers (d k : Nat) : k ≤ padded d k := by
  have he : k < (k/stride d+1)*stride d :=
    (Nat.div_lt_iff_lt_mul (stride_pos d)).mp (Nat.lt_succ_self _)
  exact Nat.le_trans (Nat.le_of_lt he) (Nat.mul_le_mul_right _ (bits_pow_bound _))

theorem padding {d k : Nat} (h : 2^(d/3) ≤ k) : padded d k ≤ 8*k := by
  have e := Nat.le_trans (width_le d) h
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Wide.pow_bits_upper (Nat.succ_pos (k/stride d))))
  rw [Nat.mul_right_comm,Nat.succ_mul]
  have := Nat.div_mul_le_self k (stride d)
  omega

theorem enough_slots {d k : Nat} (h : 2^(d/3) ≤ k) : lanes d ≤ 2^depth d k := by
  have v : lanes d * stride d ≤ k := by
    rw [stride,lanes,← Nat.pow_add,← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans v (covers d k)) (stride_pos d)

def bias (d b : Nat) (f : Table) := support (cube d) fun s => f s+(2:Int)^b

theorem bias_range (d b : Nat) (f : Table) (h : ∀ a, (f a).natAbs < 2^b) (s : Mask) :
    0 ≤ bias d b f s ∧ bias d b f s < (2:Int)^padded d (b+1) := by
  by_cases e : s ∈ cube d
  · rw [bias,support_on _ e]
    have hu := shifted_range (h s)
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) (covers d (b+1))
    have := Int.ofNat_le.mpr v
    simp only [Int.natCast_pow,Int.cast_ofNat_Int] at this
    exact ⟨hu.1,Int.lt_of_lt_of_le hu.2 this⟩
  · rw [bias,support_off _ e]; exact ⟨Int.le_refl _,Int.pow_pos (by decide)⟩

def start (x : Input) : Digit :=
  ⟨x.n,padded x.n (x.b+1),bias x.n x.b x.f,bias x.n x.b x.g,
    bias_range _ _ _ x.smallF,bias_range _ _ _ x.smallG⟩

theorem initial_value (x : Input) (u : Pair) :
    (start x).val (unmarked u) = x.sumAt (x.b+1) u.1 u.2 := by
  simp [Digit.val,start,unmarked,Item.left,Item.right,Item.flag,bias,Input.sumAt,Input.leftAt,
    Input.rightAt,prefixTable,high_final]

theorem root_value (x : Input) :
    (start x).best (complete x.n) = x.state (x.b+1) := by
  have h := x.state_correct (x.b+1) (Nat.le_refl _)
  funext s
  by_cases hs : s ∈ cube x.n
  · have u : Full (start x).n (complete x.n) := complete_full x.n
    obtain ⟨⟨a,ha,e⟩,hm⟩ := Digit.least u (s:=s) hs
    rw [complete_on hs] at ha hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨i,j,hc,he⟩,hmin⟩ := h.2 _ hs
    have t := hm _ (List.mem_map.mpr ⟨(i,j),hc.mem,rfl⟩)
    have v := hmin _ _ (cut_of_mem hp)
    rw [initial_value] at e t
    exact Int.le_antisymm (Int.le_trans t (Int.le_of_eq he.symm)) (Int.le_trans v (Int.le_of_eq e))
  · rw [h.1 _ hs]
    exact support_off _ hs

end MSSC.Heavy
