module

public import Fast.CBlocks

@[expose] public section
namespace Fast.Cascade
open Mat

variable {F I D : Type} [Field F] [Fintype D]
  {z : Bits D} {hz : dot z z = 0} {C : D → Bool}

theorem reflect_twice (z : Bits D) (hz : dot z z = 0) (x : Bits D) :
    (Ortho.reflect z hz).e ((Ortho.reflect z hz).e x) = x := by
  change x + vmul (dot z x) z + vmul (dot z (x + vmul (dot z x) z)) z = x
  rw [dot_add_right,dot_vmul',hz,mul_zero,add_zero,add_assoc,bits_twice,add_zero]

theorem reflect_lift_twice (z : Bits D) (hz : dot z z = 0) (x : D → Axis I) :
    (Ortho.reflect z hz).lift I ((Ortho.reflect z hz).lift I x) = x := by
  ext i j <;> exact congrFun (reflect_twice _ _ _) i

theorem agree_reflect (h : ∀ i, C i = true → z i = 0)
    (x y : D → Axis I) (e : ∀ i, C i = false → x i = y i) (i : D) (hi : C i = false) :
    (Ortho.reflect z hz).lift I x i = (Ortho.reflect z hz).lift I y i := by
  have hs (a : Axis I → Bit) :
      (Ortho.reflect z hz).e (fun k => a (x k)) i =
        (Ortho.reflect z hz).e (fun k => a (y k)) i := by
    have he : dot z (fun k => a (x k)) = dot z (fun k => a (y k)) := by
      apply Fintype.sum_congr
      intro k
      cases hk : C k
      · simp only [e k hk]
      · rw [h k hk,zero_mul,zero_mul]
    change a (x i) + dot z (fun k => a (x k))*z i =
      a (y i) + dot z (fun k => a (y k))*z i
    rw [e i hi,he]
  ext j
  · exact hs (fun x => x.1 j)
  · exact hs (fun x => x.2 j)

theorem reflect_idle (x : D → Axis I) (i : D) (hi : z i = 0) :
    (Ortho.reflect z hz).lift I x i = x i := by
  have h (a : Bits D) : (Ortho.reflect z hz).e a i = a i := by
    change a i + dot z a * z i = _
    rw [hi,mul_zero,add_zero]
  ext j <;> exact h _

variable [Fintype I] [DecidableEq I]

theorem reflect_disjoint (hz : dot z z = 0) (h : ∀ i, C i = true → z i = 0) :
    let r := (Ortho.reflect z hz).lift I
    re (partH C (axisH F I)) r r = partH C (axisH F I) := by
  intro r
  funext x y
  by_cases e : ∀ i, C i = false → x i = y i
  · apply Finset.prod_congr rfl
    intro i _
    change (if C i then axisH F I else idm F _) (r x i) (r y i) = _
    cases hi : C i
    · have h' : r x i = r y i := agree_reflect h x y e i hi
      simp [hi,idm,h',e i hi]
    · rw [show r x i = x i from reflect_idle x i (h i hi),
        show r y i = y i from reflect_idle y i (h i hi)]
      simp only [hi]
  have he : ¬ ∀ i, C i = false → r x i = r y i := by
    intro f
    apply e
    intro i hi
    have u := agree_reflect (hz:=hz) h (r x) (r y) f i hi
    simpa only [r,reflect_lift_twice] using u
  push Not at e he
  obtain ⟨i,hi,ei⟩ := e
  obtain ⟨j,hj,ej⟩ := he
  trans (0:F)
  · change partH C (axisH F I) (r x) (r y) = _
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj,idm,Ne.symm ej])
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,idm,Ne.symm ei])).symm

variable [DecidableEq D]

theorem partial_square (h2 : (2:F) ≠ 0) (C : D → Bool) :
    partH C (axisH F I) ⊚ partH C (axisH F I) = idm F _ := by
  rw [partH,tensor_mul,← tensor_id]
  congr 1
  funext i
  cases h : C i <;> simp [axis_square h2]

theorem reflect_within (h2 : (2:F) ≠ 0) (hz : dot z z = 0)
    (h : ∀ i, C i = false → z i = 0) :
    let r := (Ortho.reflect z hz).lift I
    re (partH C (axisH F I)) r r = partH C (axisH F I) := by
  intro r
  let B := fun i => !(C i)
  have he : partH C (axisH F I) = partH B (axisH F I) ⊚ power D (axisH F I) := by
    rw [← partH_mul C,← mul_assoc',partial_square h2,id_mul]
  have hi : re (partH B (axisH F I)) r r = partH B (axisH F I) :=
    reflect_disjoint hz (fun i hi => h i (by simpa [B] using hi))
  rw [he,← mul_re _ _ r r r,hi]
  exact congrArg _ (Ortho.lift_axis (F:=F) (Ortho.reflect z hz))

end Fast.Cascade
