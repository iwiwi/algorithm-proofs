module
public import Planar.SChain

@[expose] public section

namespace Planar.SCPU
open Cell

variable {a b k : Nat}

theorem log_mon (p : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases z : a = 0
  · rw [z,Nat.log2_zero];omega
  exact (Nat.le_log2 (show b ≠ 0 by omega)).mpr (Nat.le_trans (Nat.log2_self_le z) p)

theorem log_add (a b : Nat) : (a+b).log2 ≤ a.log2+b.log2+2 := by
  by_cases z : a+b = 0
  · rw [z,Nat.log2_zero];omega
  have u : a < 2^(a.log2+b.log2+1) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  have v : b < 2^(a.log2+b.log2+1) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
  have h := (Nat.log2_lt (k:=a.log2+b.log2+1+1) z).mpr
    (by rw [Nat.pow_succ];omega)
  omega

theorem log_mul (a b : Nat) : (a*b).log2 ≤ a.log2+b.log2+2 := by
  by_cases z : a*b = 0
  · rw [z,Nat.log2_zero];omega
  have h := (Nat.log2_lt (k:=a.log2+1+(b.log2+1)) z).mpr (by
    rw [Nat.pow_add];exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_log2_self Nat.lt_log2_self)
  omega

theorem abs_rem (a b : Int) : (a%b).natAbs ≤ a.natAbs+b.natAbs := by
  by_cases z : b = 0
  · simp [z]
  have := Int.emod_nonneg a z
  have := Int.emod_lt a z
  omega

theorem abs_div (a b : Int) : (a/b).natAbs ≤ a.natAbs+(a.natAbs+b.natAbs) := by
  by_cases z : b = 0
  · simp [z]
  have u : (a/b).natAbs ≤ b.natAbs*(a/b).natAbs :=
    Nat.le_mul_of_pos_left _ (by omega)
  rw [←Int.natAbs_mul,show b*(a/b) = a-a%b by have := Int.emod_add_mul_ediv a b;omega] at u
  exact Nat.le_trans u (Nat.le_trans (Int.natAbs_sub_le ..)
    (Nat.add_le_add_left (abs_rem ..) _))

namespace Ctx
universe u v
variable {I : Type u} {J : Type v} {G : Ctx I}
    {x y z : I → Int} {a b c : I → Nat}

theorem Count.mono (p : G.Count a) (h : ∀ i, b i ≤ a i) : G.Count b :=
  Small.le p (fun i => Nat.add_le_add_right (log_mon (h i)) _)

theorem Count.add (p : G.Count a) (q : G.Count b) : G.Count (fun i => a i+b i) := by
  apply (Small.add p q).le
  intro i; simp only [bits,Int.natAbs_natCast];have := log_add (a i) (b i);omega

theorem Count.mul (p : G.Count a) (q : G.Count b) : G.Count (fun i => a i*b i) := by
  apply (Small.add p q).le
  intro i; simp only [bits,Int.natAbs_natCast];have := log_mul (a i) (b i);omega

theorem Count.const (G : Ctx I) (k : Nat) : G.Count (fun _ => k) :=
  Small.const _ (bits k)

theorem Count.pow (p : G.Count a) (k : Nat) : G.Count (fun i => a i^k) := by
  induction k with
  | zero => simpa using Count.const G 1
  | succ k ih => simpa only [Nat.pow_succ] using ih.mul p

theorem count_size (G : Ctx I) : G.Count G.size := G.small_log

theorem Polynomial.count (p : G.Polynomial a) : G.Count a := by
  obtain ⟨k,h⟩ := p
  exact ((G.count_size.add (Count.const G 2)).pow k).mono h

theorem Small.count (p : G.Small a) : G.Count a := by
  apply (p.add (Small.const _ 2)).le
  intro i
  simp only [bits,Int.natAbs_natCast]
  have z := log_mon (Nat.le_of_lt (Nat.lt_two_pow_self (n:=a i)))
  rw [Nat.log2_two_pow] at z
  exact Nat.add_le_add_right z _

theorem Word.count (p : G.Word x) : G.Count (fun i => (x i).natAbs) := by
  simpa only [Word,Count,bits,Int.natAbs_natCast] using p

theorem Count.abs (p : G.Count (fun i => (x i).natAbs)) : G.Word x := by
  simpa only [Word,Count,bits,Int.natAbs_natCast] using p

theorem Word.add (p : G.Word x) (q : G.Word y) : G.Word (fun i => x i+y i) :=
  Count.abs ((p.count.add q.count).mono (fun _ => Int.natAbs_add_le ..))

theorem Word.sub (p : G.Word x) (q : G.Word y) : G.Word (fun i => x i-y i) :=
  Count.abs ((p.count.add q.count).mono (fun _ => Int.natAbs_sub_le ..))

theorem Word.mul (p : G.Word x) (q : G.Word y) : G.Word (fun i => x i*y i) :=
  Count.abs ((p.count.mul q.count).mono (fun _ => Nat.le_of_eq (Int.natAbs_mul ..)))

theorem Word.rem (p : G.Word x) (q : G.Word y) : G.Word (fun i => x i%y i) :=
  Count.abs ((p.count.add q.count).mono (fun _ => abs_rem ..))

theorem Word.div (p : G.Word x) (q : G.Word y) : G.Word (fun i => x i/y i) :=
  Count.abs ((p.count.add (p.count.add q.count)).mono (fun _ => abs_div ..))

theorem Word.select (p : G.Word x) (q : G.Word y)
    (h : ∀ i, z i = x i ∨ z i = y i) : G.Word z := by
  apply (Small.add p q).le
  intro i
  rcases h i with t|t <;> simp [t]

end Ctx
end Planar.SCPU
