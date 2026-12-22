module

public import RangeMode.MeetSpread

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Shape

def cone (p : Shape) (s : Nat) (x : Vec) (i j k : Nat) :=
  p.val s x i k - (p.pos s x k-j)*2^(2*i)

/-- Monotone extension of the hash on occupied positions. -/
def image (p : Shape) (s : Nat) (x : Vec) (i j : Nat) :=
  let f := p.cone s x i j
  f (Directory.champion f p.m)

theorem image_lt {p : Shape} (s : Nat) (x : Vec) {i : Nat} (hi : i ≤ p.r) (j : Nat) :
    p.image s x i j < p.Z := by
  unfold image cone
  apply Nat.lt_of_le_of_lt (Nat.sub_le ..)
  exact Nat.lt_of_lt_of_le (hash_bound (p.reg hi) _ _)
    (Nat.pow_le_pow_right (by decide) (p.bits_le hi))

theorem image_ok {p : Shape} (s : Nat) (x : Vec) {i k : Nat} (hi : i ≤ p.r)
    (hk : k < p.m) : p.image s x i (p.pos s x k) = p.val s x i k := by
  obtain ⟨ha,hb⟩ := Directory.champion_spec p.mp (p.cone s x i (p.pos s x k))
  apply Nat.le_antisymm
  · exact Nat.sub_le_iff_le_add.mpr (stretch hi ha hk)
  have := hb k hk
  simpa only [image,cone,Nat.sub_self,Nat.zero_mul,Nat.sub_zero] using this

theorem close {p : Shape} {s i j l : Nat} {x : Vec} :
    p.image s x i j ≤ p.image s x i l + (j-l)*2^(2*i) := by
  let k := Directory.champion (p.cone s x i j) p.m
  have hk : k < p.m := (Directory.champion_spec p.mp _).1
  have hh := (Directory.champion_spec p.mp (p.cone s x i l)).2 k hk
  change p.cone s x i l k ≤ p.image s x i l at hh
  change p.cone s x i j k ≤ _
  have he := Nat.mul_le_mul_right (2^(2*i))
    (show p.pos s x k-l ≤ (p.pos s x k-j)+(j-l) by omega)
  rw [Nat.add_mul] at he
  unfold cone at *
  omega

theorem ordered {p : Shape} {s i j l : Nat} {x : Vec} (h : j ≤ l) :
    p.image s x i j ≤ p.image s x i l := by
  have hi := close (p := p) (s := s) (i := i) (x := x) (j := j) (l := l)
  simpa only [Nat.sub_eq_zero_of_le h,Nat.zero_mul,Nat.add_zero] using hi

end Shape

end RangeMode.Meet
