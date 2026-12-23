module

public import Convolution.Ultra.Sequence

@[expose] public section
set_option autoImplicit false

/-! With eight to the dimension leaves, padding costs at most one
additional bit per leaf. Bias and the initial cuts agree with the
ordinary signed digit algorithm. -/

namespace MSSC.Ultra
open Heavy

def threshold (d : Nat) := 2^(d*d+3*d)
def height (d : Nat) := 3*d
def chunk (d k : Nat) := k / 2^height d + 1
def length (d k : Nat) := 2^height d * chunk d k

theorem cover (d k : Nat) : k ≤ length d k := by
  unfold length chunk
  rw [Nat.mul_comm]
  exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mp (Nat.lt_succ_self _))

theorem width_bound {d k : Nat} (h : threshold d ≤ k) : 2^(d*d) ≤ chunk d k := by
  unfold threshold at h
  rw [Nat.pow_add] at h
  exact Nat.le_succ_of_le ((Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr h)

theorem cost {d k : Nat} (h : threshold d ≤ k) : length d k ≤ k*2 := by
  have hm : 2^height d ≤ k := Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ (d*d))) h
  unfold length chunk
  rw [Nat.mul_comm,Nat.succ_mul,Nat.mul_two]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) hm

theorem bound (d b : Nat) (f : Table) (h : ∀ a, (f a).natAbs < 2^b) (s : Mask) :
    0 ≤ bias d b f s ∧ bias d b f s < (2:Int)^length d (b+1) := by
  by_cases e : s ∈ cube d
  · rw [bias,support_on _ e]
    have hu := shifted_range (h s)
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) (cover d (b+1))
    have := Int.ofNat_le.mpr v
    simp only [Int.natCast_pow,Int.cast_ofNat_Int] at this
    exact ⟨hu.1,Int.lt_of_lt_of_le hu.2 this⟩
  · rw [bias,support_off _ e]; exact ⟨Int.le_refl _,Int.pow_pos (by decide)⟩

def root (x : Input) : Digit :=
  ⟨x.n,length x.n (x.b+1),bias x.n x.b x.f,bias x.n x.b x.g,
    bound _ _ _ x.smallF,bound _ _ _ x.smallG⟩

theorem root_value (x : Input) :
    (root x).best (complete x.n) = x.state (x.b+1) := by
  rw [← Heavy.root_value x]
  have e (s) : ((complete x.n) s).map (root x).val = ((complete x.n) s).map (start x).val := by
    apply List.map_congr_left
    intro a ha
    by_cases hs : s ∈ cube x.n
    · rw [complete_on hs] at ha
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
      simp [Digit.val,root,start,unmarked,Item.flag]
    · simp [complete,restrict,hs] at ha
  simp only [Digit.best,show (root x).n = (start x).n from rfl,e]

end MSSC.Ultra
