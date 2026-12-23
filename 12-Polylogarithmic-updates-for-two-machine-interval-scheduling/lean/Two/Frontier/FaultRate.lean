module
public import Two.Frontier.Power

@[expose] public section
namespace Two
open Keys Duo Change

namespace Notice

/-- One deletion path, with no erasure off that path. -/
structure Narrow (H h n : Nat) (q : Notice) : Prop where
  one : q.cuts.base.size ≤ n
  two : q.cuts.mid.size ≤ h*n
  three : q.cuts.endpts.size ≤ h*amp H 2 1 n

variable {H h n i j : Nat} {q x y : Notice} {P : Int} {l r : Change Face}

theorem calm (H h n : Nat) : Narrow H h n quiet :=
  ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem Narrow.small (u : Large H) (len : h ≤ H) (a : Narrow H h n q) :
    q.cuts.weight ≤ amp H 4 2 n := by
  have b : h*n ≤ amp H 1 1 n := by simpa only [amp,Nat.pow_zero,Nat.one_mul] using amp_hm len 0 0 n
  have c := amp_hm len 2 1 n
  have := u.raise (show 1 ≤ 3 by decide) (show 1 ≤ 2 by decide) n
  have := u.minAmp 3 2 n
  have := u.boost 3 2 n
  cases a; unfold Book.weight; simp only [Nat.reduceAdd] at *; omega

theorem Narrow.up (hp : 0 < P) (u : Large H) (len : h ≤ H) (s : Sound P r y)
    (a : Narrow H h i x) (b : Narrow H h j y) (e : i+j ≤ n) (l : Change Face)
    (k : Keys) : Narrow H (h+1) n ⟨meet P l r x y,k⟩ := by
  have w := s.bound hp l x
  have z := Nat.mul_le_mul_left h e
  rw [Nat.mul_add] at z
  have v := amp_dist H h 2 1 e
  have c : h*n ≤ amp H 1 1 n := by simpa only [amp,Nat.pow_zero,Nat.one_mul] using amp_hm len 0 0 n
  have := u.minAmp 1 1 n
  have := u.boost 1 1 n
  obtain ⟨_,_,_⟩ := a
  obtain ⟨_,_,_⟩ := b
  simp only [Nat.reduceAdd] at *
  constructor <;> simp only [Nat.succ_mul] <;> omega

end Notice


end Two
