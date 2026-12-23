module

public import Fast.CMiddle

@[expose] public section
namespace Fast.Cascade
open Mat

variable {F D I : Type} [Field F] [Fintype D]

def link (d : Bits D) : Bits (Option D)
  | none => 1
  | some k => d k

def pad (s : Ortho D) : Ortho (Option D) where
  e := ((splitOpt D Bit).trans (Equiv.prodCongr (Equiv.refl _) s.e)).trans (splitOpt D Bit).symm
  add x y := by
    funext i
    cases i with
    | none => rfl
    | some k => exact congrFun (s.add (fun i => x (some i)) (fun i => y (some i))) k
  iso x y := by
    unfold dot
    rw [Fintype.sum_option,Fintype.sum_option]
    exact congrArg (x none*y none + ·) (s.iso (fun i => x (some i)) (fun i => y (some i)))

theorem pad_link (s : Ortho D) (x : Bits D) : (pad s).e (link x) = link (s.e x) := by
  funext i
  cases i <;> rfl

/-- Auxiliary directions have binary self-product one. -/
structure Direction (D : Type) [Fintype D] where
  x : Bits D
  normal : dot x x = 1

namespace Direction

def roll (d : Direction D) (s : Ortho D) : Direction D :=
  ⟨s.e d.x,(s.iso _ _).trans d.normal⟩

theorem link_zero (d : Direction D) : dot (link d.x) (link d.x) = 0 := by
  unfold dot
  rw [Fintype.sum_option]
  change (1:Bit)*1 + dot d.x d.x = _
  rw [d.normal,one_mul,bit_twice]

def swap (d : Direction D) : Rot D := Ortho.reflect (link d.x) d.link_zero

theorem conjugate (d : Direction D) (s : Ortho D) (x : Bits (Option D)) :
    (d.roll s).swap.e ((pad s).e x) = (pad s).e (d.swap.e x) := by
  change (pad s).e x + vmul (dot (link (s.e d.x)) ((pad s).e x)) (link (s.e d.x)) =
    (pad s).e (x + vmul (dot (link d.x) x) (link d.x))
  rw [← pad_link,(pad s).iso,(pad s).add,(pad s).vm]

theorem rolled (d : Direction D) (s : Ortho D) (x : Option D → Axis I) :
    (d.roll s).swap.lift I ((pad s).lift I x) = (pad s).lift I (d.swap.lift I x) := by
  ext i j <;> exact congrFun (d.conjugate s _) i

variable [Fintype I] [DecidableEq I] [DecidableEq D]

theorem avoid (d : Direction D) : Avoid d.swap (fun i => decide (i = none)) := by
  rintro (_|k) h
  · change (1:Bit) + dot (link d.x) (unitBit none) * 1 = 0
    rw [unit_apply']
    simp [link]
  simp at h

theorem within (h2 : (2:F) ≠ 0) {d : Direction D} {C : D → Bool}
    (h : ∀ i, C i = false → d.x i = 0) :
    re (partH (withMain C) (axisH F I)) (d.swap.lift I) (d.swap.lift I) =
      partH (withMain C) (axisH F I) := by
  apply reflect_within h2 d.link_zero
  rintro (_|k) he
  · simp [withMain] at he
  exact h k he

omit [DecidableEq D] in
theorem outside {d : Direction D} {C : D → Bool} (h : ∀ i, C i = true → d.x i = 0) :
    re (partH (without C) (axisH F I)) (d.swap.lift I) (d.swap.lift I) =
      partH (without C) (axisH F I) := by
  apply reflect_disjoint d.link_zero
  rintro (_|k) he
  · simp [without] at he
  exact h k he

theorem miss {d : Direction D} {k : D} (h : d.x k = 0) :
    re (oneAxis (some k) (axisH F I)) (d.swap.lift I) (d.swap.lift I) =
      oneAxis (some k) (axisH F I) := by
  have e : oneAxis (some k) (axisH F I) =
      partH (fun i => decide (some k = i)) (axisH F I) := by
    simp [oneAxis,partH]
  rw [e]
  apply reflect_disjoint d.link_zero
  intro i hi
  have he := of_decide_eq_true hi
  subst i
  exact h

end Direction

end Fast.Cascade
