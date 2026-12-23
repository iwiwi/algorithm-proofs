module

public import Fast.CReflect

@[expose] public section
namespace Fast.Cascade
open Mat

variable {F X D I : Type} [Field F] [Fintype X] [DecidableEq X]

theorem slide_right (N : Mat F X X) (a b : Equiv.Perm X)
    (h : re N a a = N) : re N a b = re (idm F X) a b ⊚ N := by
  conv_rhs => rhs; rw [← h]
  rw [mul_re,id_mul]

omit [DecidableEq X] in
theorem slide_left {N : Mat F X X} (M : Mat F X X) (a : Equiv.Perm X)
    {b : Equiv.Perm X} (h : re N b b = N) : N ⊚ re M a b = re (N ⊚ M) a b := by
  conv_lhs => lhs; rw [← h]
  rw [mul_re]

omit [DecidableEq X] in
theorem slide_last {N : Mat F X X} (M : Mat F X X) {a : Equiv.Perm X}
    (b : Equiv.Perm X) (h : re N a a = N) : re M a b ⊚ N = re (M ⊚ N) a b := by
  conv_lhs => rhs; rw [← h]
  rw [mul_re]

omit [DecidableEq X] in
theorem slide_mid {N : Mat F X X} (M : Mat F X X) {a b : Equiv.Perm X}
    (ha : re N a a = N) (hb : re N b b = N) (hc : N ⊚ M = M ⊚ N) :
    N ⊚ re M a b = re M a b ⊚ N := by
  classical
  rw [slide_left _ a hb,slide_last _ b ha,hc]

variable [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

def without (C : D → Bool) : Option D → Bool := fun i => i.elim false C
def withMain (C : D → Bool) : Option D → Bool := fun i => i.elim true C

def first (F I D : Type) [Field F] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] :=
  oneAxis (none : Option D) (axisH F I)

theorem append_axis (C : D → Bool) :
    partH (without C) (axisH F I) ⊚ first F I D = partH (withMain C) (axisH F I) := by
  rw [partH,first,oneAxis,tensor_mul,partH]
  congr 1
  funext i
  cases i <;> simp [without,withMain]
  rfl

theorem drop_axis (h2 : (2:F) ≠ 0) (C : D → Bool) :
    partH (withMain C) (axisH F I) ⊚ partH (without C) (axisH F I) = first F I D := by
  rw [partH,partH,tensor_mul,first,oneAxis]
  congr 1
  funext i
  cases i with
  | none => simp [without,withMain]
  | some i => cases h : C i <;> simp [without,withMain,h,axis_square h2]

theorem first_comm (k : D) :
    oneAxis (some k) (axisH F I) ⊚ first F I D =
      first F I D ⊚ oneAxis (some k) (axisH F I) := by
  rw [first,oneAxis,oneAxis,tensor_mul,tensor_mul]
  congr 1
  funext i
  cases i <;> simp

theorem drop_rest (h2 : (2:F) ≠ 0) :
    power (Option D) (axisH F I) ⊚ partH (without (fun _ : D => true)) (axisH F I)
      = first F I D := by
  have e : partH (withMain (fun _ : D => true)) (axisH F I) =
      power (Option D) (axisH F I) := by
    unfold partH power
    congr 1
    funext i
    cases i <;> simp [withMain]
  rw [← e,drop_axis h2]

/-- A covered block uses just one direction at the middle. -/
theorem move_middle (h2 : (2:F) ≠ 0) (s t : Rot D) (C : D → Bool)
    (hs : re (partH (withMain C) (axisH F I)) (s.lift I) (s.lift I) =
      partH (withMain C) (axisH F I))
    (ht : re (partH (without C) (axisH F I)) (t.lift I) (t.lift I) =
      partH (without C) (axisH F I)) :
    let H := partH (without C) (axisH F I)
    H ⊚ re (first F I D) (s.lift I) (t.lift I) ⊚ H =
      re (power (Option D) (axisH F I)) (s.lift I) (t.lift I) ⊚
        partH (without (fun _ => true)) (axisH F I) := by
  dsimp only
  rw [slide_left _ _ ht,append_axis,slide_right _ _ (t.lift I) hs,
      mul_assoc',drop_axis h2,slide_right _ _ (t.lift I) (s.lift_axis),
      mul_assoc',drop_rest h2]

end Fast.Cascade
