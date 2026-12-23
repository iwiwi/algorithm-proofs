module
public import Two.Frontier.SizeRule

@[expose] public section
namespace Two.Clock
open Label Machine

def unit (m : Nat) := 42*(height m+1)+1
def limit (m t : Nat) := m+1+t

theorem unit_le (m : Nat) : unit m ≤ H m := by
  have := two m
  unfold unit height H; omega

theorem H_le (m : Nat) : H m ≤ L m^28 := by
  rw [show 28=27+1 by decide,Nat.pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 100000000≤2^27)
    (Nat.pow_le_pow_left (two m) 27))

theorem low (m : Nat) : bits m ≤ L m := bits_mono (by simp; omega)

theorem inner (m : Nat) : bits (L m) ≤ L m+2 := by
  have e : (L m).log2 < L m := logUpper (Nat.lt_two_pow_self) (pos _)
  simp only [bits,Int.natAbs_natCast] at *
  omega

theorem bitsH (m : Nat) : bits (H m) ≤ 31+L m := by
  have k : bits (H m) ≤ bits ((2:Int)^logH m) :=
    bits_mono (by rw [Int.natAbs_pow,Int.natAbs_natCast]; exact H_pow _)
  have := bits_pow (logH m)
  have := inner m
  unfold logH at *
  omega

theorem bits_product (m n : Nat) : bits (m*n:Nat) ≤ bits m+bits n := by
  rw [Int.natCast_mul]
  exact bits_math .mul _ _

theorem bits_sum (m n : Nat) : bits (m+n:Nat) ≤ bits m+bits n := by
  rw [Int.natCast_add]
  exact bits_math .add _ _

variable {m t d a : Nat}

theorem current (m : Nat) (t : Nat) (h : t < m+1) : t≤m := by
  omega

theorem save (m t : Nat) (h : t < m+1) : limit m t ≤ 2*(m+1) := by
  unfold limit; omega

theorem room (h : t < m+1) (p : d≤unit m*t) (e : a≤2*d) :
    (config m).room (m+a) := by
  have l := Nat.mul_le_mul (unit_le m) (current m t h)
  have z : bits a ≤ bits (2*(H m*m):Nat) := bits_mono (by
    simp only [Int.natAbs_natCast]; omega)
  have := bits_product 2 (H m*m)
  have := bits_product (H m) m
  have := bits_sum m a
  have := bitsH m
  have := low m
  have := two m
  have : bits (2:Nat)=3 := by decide
  change 3*bits (m+a:Nat)+1≤H m
  unfold H at *
  omega

theorem inner_bound (p : d≤unit m*t) (e : a≤2*d) :
    a ≤ amp (H m) 2 1 t := by
  have := Nat.le_trans p (Nat.mul_le_mul_right t (unit_le m))
  rw [amp,Nat.pow_one,Nat.mul_assoc]
  exact Nat.le_trans e (Nat.mul_le_mul (by decide) (by assumption))

/-- Keep initial work separate. No multiplication by the relabeling rate
or by the age of the edit history applies to the baseline. -/
theorem account {g : Grove} (v : g.Good (config m)) (b : g.base=m)
    (_h : t < m+1) (p : d≤unit m*t) (e : g.age≤2*d) :
    m+1+t+d+g.cost (config m) ≤ amp (H m) 50 1 (m+1)+amp (H m) 50 4 t := by
  have c := v.bound
  rw [b] at c
  have l : amp (H m) 45 1 m ≤ amp (H m) 49 1 (m+1) :=
    Nat.le_trans (amp_mono _ _ _ (Nat.le_succ _)) ((large m).raise (by decide) (by decide) _)
  have r : amp (H m) 45 3 g.age ≤ amp (H m) 49 4 t :=
    Nat.le_trans (amp_move (H m) 45 3 (inner_bound p e))
      ((large m).raise (by decide) (by decide) _)
  have a := Nat.le_trans p (Nat.mul_le_mul_right _ (unit_le m))
  have z : H m * t ≤ amp (H m) 49 4 t :=
    by simpa only [amp,Nat.pow_one,Nat.pow_zero,Nat.one_mul] using
        (large m).raise (by decide : 0≤49) (by decide : 1≤4) t
  have := (large m).minAmp 49 1 (m+1)
  have := (large m).minAmp 49 4 t
  have := (large m).boost 49 1 (m+1)
  have := (large m).boost 49 4 t
  change g.cost (config m) ≤ amp (H m) 45 1 m+amp (H m) 45 3 g.age at c
  simp only [Nat.reduceAdd] at *
  omega

end Two.Clock
