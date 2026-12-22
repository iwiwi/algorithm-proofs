module

public import RangeMode.Cube

@[expose] public section

namespace RangeMode.Patch
open Probe

/-- The low p bits of j, read in reverse order. -/
def rev : Nat → Nat → Nat
  | 0, _ => 0
  | p+1, j => j%2 * 2^p + rev p (j/2)

theorem rev_lt (p j : Nat) : rev p j < 2^p := by
  induction p generalizing j with
  | zero => simp [rev]
  | succ p ih =>
    rw [rev,Nat.pow_succ]
    have hl := ih (j/2)
    have hm := Nat.mul_le_mul_right (2^p) (show j%2 ≤ 1 by omega)
    omega

theorem rev_add (u v j : Nat) :
    rev (v+u) j = rev u (j/2^v) + 2^u * rev v j := by
  induction v generalizing j with
  | zero => simp [rev]
  | succ v ih =>
    rw [Nat.succ_add,rev,ih,rev,Nat.div_div_eq_div_mul,
      Nat.pow_succ',Nat.pow_add]
    grind

theorem rev_distinct {v j j' : Nat} (h : j/2^v = j'/2^v) (hr : rev v j = rev v j') : j = j' := by
  induction v generalizing j j' with
  | zero => simpa using h
  | succ v ih =>
    rw [rev,rev] at hr
    obtain ⟨hd,he⟩ := Mix.join_eq (rev_lt v (j/2)) (rev_lt v (j'/2)) hr
    rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at h
    have hh := ih h he
    omega

def value (p i j : Nat) := i%2^p + rev p j

/-- Fixing two aligned blocks with product of lengths 2^p leaves
at most one candidate pair for any prescribed value. -/
theorem aligned {u v i j i' j' : Nat} (hl : i/2^u = i'/2^u)
    (hr : j/2^v = j'/2^v) (he : value (v+u) i j = value (v+u) i' j') :
    i = i' ∧ j = j' := by
  have hi (a : Nat) : a%2^(v+u) = a%2^u + 2^u*(a / 2^u % 2^v) := by
    rw [Nat.add_comm v u,Nat.pow_add,Nat.mod_mul]
  unfold value at he
  rw [hi,hi,rev_add,rev_add,hl,hr] at he
  have hx : Mix.join (2^u) (rev v j) (i % 2^u) =
      Mix.join (2^u) (rev v j') (i' % 2^u) := by
    unfold Mix.join
    rw [Nat.mul_comm (rev v j),Nat.mul_comm (rev v j')]
    omega
  have hp : 0 < 2^u := Nat.pow_pos (by decide)
  obtain ⟨h1,h2⟩ := Mix.join_eq (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hx
  have h3 := Nat.div_add_mod i (2^u)
  rw [hl,h2,Nat.div_add_mod] at h3
  exact ⟨h3.symm,rev_distinct hr h1⟩

/-- Number of aligned blocks of length a that an arbitrary interval
of length h can meet, upper bounded in two different ways. -/
def slots (h a : Nat) := min h (h/a+2)

theorem slot_lt {i s h a : Nat} (ha : 0 < a) (hl : s ≤ i) (hr : i < s+h) :
    i/a - s/a < slots h a := by
  apply Nat.lt_min.mpr
  constructor
  · have hle := Nat.le_mul_of_pos_right (h-1) ha
    have hb : i/a ≤ (s + (h-1)*a)/a := Nat.div_le_div_right (by omega)
    rw [Nat.add_mul_div_right _ _ ha] at hb
    omega
  · have hs := Nat.div_add_mod s a
    have ht := Nat.div_add_mod h a
    have hsm := Nat.mod_lt s ha
    have htm := Nat.mod_lt h ha
    have hx : i/a < h/a + s/a + 2 := by
      rw [Nat.div_lt_iff_lt_mul ha,Nat.add_mul,Nat.add_mul,
        Nat.mul_comm (h/a),Nat.mul_comm (s/a)]
      omega
    have h0 := Nat.zero_le (h/a)
    omega

theorem index_eq {i s i' a : Nat} (hl : s ≤ i) (hr : s ≤ i')
    (he : i/a-s/a = i'/a-s/a) : i/a = i'/a := by
  have hu : s/a ≤ i/a := Nat.div_le_div_right hl
  have hv : s/a ≤ i'/a := Nat.div_le_div_right hr
  omega

theorem choose_grid (p h w : Nat) :
    ∃ u v, p = v+u ∧
      2^p*(slots h (2^u) * slots w (2^v)) ≤ 4*2^p + 4*(h*w) := by
  by_cases he : 2^p ≤ h
  · refine ⟨p,0,by simp,?_⟩
    have hh := Nat.mul_div_le h (2^p)
    have hx : 2^p * (h/2^p+2) ≤ 3*h := by rw [Nat.mul_add]; omega
    rw [← Nat.mul_assoc]
    have hu := Nat.mul_le_mul_left (2^p) (Nat.min_le_right h (h/2^p+2))
    have hv := Nat.mul_le_mul (Nat.le_trans hu hx) (Nat.min_le_left w (w/2^0+2))
    rw [Nat.mul_assoc 3] at hv
    unfold slots; omega
  by_cases hz : h = 0
  · exact ⟨0,p,rfl,by simp [slots,hz]⟩
  let u := h.log2+1
  let v := p-u
  have hu : u ≤ p := (Nat.log2_lt hz).mpr (by omega)
  have ht : h < 2^u := (Nat.log2_lt hz).mp (Nat.lt_succ_self _)
  have ha : 2^u ≤ 2*h := by
    unfold u; rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le hz)
  have hb : p = v+u := (Nat.sub_add_cancel hu).symm
  refine ⟨u,v,hb,?_⟩
  have hn : slots h (2^u) ≤ 2 := by
    unfold slots; rw [Nat.div_eq_of_lt ht]; exact Nat.min_le_right _ _
  have hw : 2^p*(w/2^v) ≤ 2*(h*w) := by
    rw [hb,Nat.add_comm v u,Nat.pow_add,Nat.mul_assoc,← Nat.mul_assoc 2]
    exact Nat.mul_le_mul ha (Nat.mul_div_le _ _)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hn (Nat.min_le_right w (w/2^v+2))))
  rw [Nat.mul_left_comm (2^p) 2, Nat.mul_add (2^p)]
  omega

end RangeMode.Patch
