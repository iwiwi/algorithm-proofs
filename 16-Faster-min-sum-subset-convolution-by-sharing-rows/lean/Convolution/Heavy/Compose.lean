module

public import Convolution.Heavy.Step

@[expose] public section
set_option autoImplicit false

/-! A joined digit and its two children have exactly the same outgoing
rows, including their order. The high gap is absorbed by the lower
digit before the new flag is set. -/

namespace MSSC.Heavy.Digit
variable {q u v : Digit} {r : Rows} {s : Mask} {a : Item}

theorem Join.skip (j : Join q u v) (h : Full q.n r) (hs : s ∈ cube q.n) (ha : a ∈ r s)
    (e : ¬ good (u.best r s) (u.val a)) : q.best r s + 2 ≤ q.val a := by
  have hu := (least (j.higher h) (s:=s) (by rw [j.1]; exact hs)).2 _ ha
  have g : u.best r s+2 ≤ u.val a := by rw [good_iff] at e; omega
  have p := Int.mul_le_mul_of_nonneg_right g
    (Int.pow_nonneg (m:=v.w) (by decide : (0:Int) ≤ 2))
  rw [Int.add_mul] at p
  rw [j.val hs ((h _ hs).2 _ ha),j.exact h s]
  have := j.tight h hs
  have := (v.left a.left).1
  have := (v.right a.right).1
  omega

theorem keep_change {t : Item} {m k : Int}
    (h : q.val a - m = v.val t - k) (hl : t.left = a.left) (hr : t.right = a.right) :
    q.keep m a = v.keep k t := by
  have e₀ : q.val a=m ↔ v.val t=k := by omega
  have e₁ : q.val a=m+1 ↔ v.val t=k+1 := by omega
  simp only [keep,e₀,e₁,Item.mark,hl,hr]

theorem Join.keep (j : Join q u v) (h : Full q.n r) (hs : s ∈ cube q.n) (ha : a ∈ r s) :
    q.keep (q.best r s) a =
      (u.keep (u.best r s) a).flatMap (v.keep (v.best (u.next r) s)) := by
  by_cases e : good (u.best r s) (u.val a)
  · let t := a.mark (u.val a - u.best r s)
    have h₁ : u.keep (u.best r s) a = [t] := by
      rcases good_iff.mp e with g|g
      · simp [Digit.keep,t,g]
      · simp [Digit.keep,t,g,show u.best r s + 1 - u.best r s = 1 by omega,show u.best r s+1 ≠ u.best r s by omega]
    have h₂ := carry v (show t ∈ u.keep (u.best r s) a by rw [h₁]; simp)
    rw [h₁,List.flatMap_singleton]
    refine keep_change ?_ rfl rfl
    rw [j.val hs ((h _ hs).2 _ ha),j.exact h s]
    omega
  · have g := j.skip h hs ha e
    rw [good_iff] at e
    simp [Digit.keep,show q.val a ≠ q.best r s by omega,
      show q.val a ≠ q.best r s+1 by omega,show u.val a ≠ u.best r s by omega,
      show u.val a ≠ u.best r s+1 by omega]

theorem Join.rows (j : Join q u v) (h : Full q.n r) : q.next r = v.next (u.next r) := by
  funext s
  by_cases hs : s ∈ cube q.n
  · rw [next_on hs,next_on (show s ∈ cube v.n by rw [j.2.1]; exact hs),
      next_on (show s ∈ cube u.n by rw [j.1]; exact hs),List.flatMap_assoc]
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    exact fun _ ha => j.keep h hs ha
  · simp [next,restrict,j.2.1,hs]

end MSSC.Heavy.Digit
