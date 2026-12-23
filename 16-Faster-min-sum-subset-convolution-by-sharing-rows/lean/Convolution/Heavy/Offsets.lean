module

public import Convolution.Heavy.Centers

@[expose] public section
set_option autoImplicit false

/-! Twelve ordinary searches, four tags times three guards. Their
product preserves all five tests simultaneously, for both gap bits. -/

namespace MSSC.Heavy

def tags (w : Nat) : List Int :=
  [-1,1,-1-(2:Int)^w,1-(2:Int)^w]

def Digit.task (q : Digit) (z : Table) : Chunks.Data :=
  (q.X,q.Y,z,tags q.w)

def Digit.lock (q : Digit) (z : Table) :=
  (q.task z).lock q.n (q.w+2)

def Bounded (q : Digit) (z : Table) := ∀ s, (z s).natAbs ≤ 2^(q.w+2)

variable {q : Digit} {z : Table} {s : Mask} {a : Item} {d : Int}

theorem Bounded.short (h : Bounded q z) : Chunks.Short (q.task z) (q.w+2) := by
  have ht := Nat.two_pow_pos q.w
  constructor
  · intro s
    have hx := bound_digit (q.left s)
    have hy := bound_digit (q.right s)
    exact ⟨Nat.le_trans hx (Nat.pow_le_pow_right (by decide) (by omega)),
      Nat.le_trans hy (Nat.pow_le_pow_right (by decide) (by omega)),h s⟩
  · intro t hh
    have he : ((2^q.w:Nat):Int) = (2:Int)^q.w := Int.natCast_pow 2 _
    change t ∈ tags q.w at hh
    simp [tags] at hh
    rw [Nat.pow_add,show 2^2=4 from rfl]
    omega

theorem tagged (ha : Eligible s a) (hd : d ∈ shifts) (w : Nat) :
    ∃ t ∈ tags w, ∃ c, Chunks.near c ∧ d - a.flag * (2:Int)^w = t + c := by
  have he : -2 ≤ d ∧ d ≤ 2 := by simp [shifts] at hd; omega
  let t : Int := if d < 0 then -1 else 1
  refine ⟨t-a.flag*(2:Int)^w,?_,d-t,?_,by omega⟩
  · rcases ha.2 with e|e <;> rw [e] <;> unfold t <;> split <;> simp [tags]
  · unfold Chunks.near t; split <;> omega

theorem Bounded.certify (h : Bounded q z) (hs : s ∈ cube q.n)
    (ha : Eligible s a) (hd : d ∈ shifts) :
    q.val a % (q.lock z:Int) = (z s + d) % (q.lock z:Int) ↔ q.val a = z s + d := by
  constructor
  · intro e
    have hv := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
    obtain ⟨t,ht,c,hc,he⟩ := tagged ha hd q.w
    have eq : q.val a - (z s+d) = q.X a.left + q.Y a.right - (z s+t+c) := by
      unfold Digit.val; omega
    rw [eq] at hv
    have hm : q.X a.left + q.Y a.right = z s+t+c := h.short.certify hs ha.1 ht hc hv
    omega
  · exact fun e => congrArg (fun u => u % (q.lock z:Int)) e

end MSSC.Heavy
