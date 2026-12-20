module

-- Adapted from SplitPriceSplineConst and SplitPriceSpline1D, SortForge (MIT, copyright 2026 totomanov).
-- Pinned provenance and license in THIRD_PARTY.md.
public import Coord.SplineCore

@[expose] public section

namespace SplineBridge
open Polygon SplineCore SplinePotential
theorem h_evalFrac_mul {num den : Nat} (hden : 0 < den) (hle : num ≤ den) :
    ((hTree.evalFrac num den : Nat) : Rat) = h ((num : Rat) / (den : Rat)) * ((Sh : Rat) * (D : Rat) * (den : Rat)) := by
  have h1 := h_evalFrac_eq hden hle
  have hS : (Sh : Rat) ≠ 0 := by unfold Sh; decide
  have hD : (D : Rat) ≠ 0 := by unfold D; decide
  have hd : (den : Rat) ≠ 0 := by have : ((0 : Nat) : Rat) < (den : Rat) := Rat.natCast_lt_natCast.mpr hden; grind
  rw [← h1]; exact (Rat.div_mul_cancel (by grind)).symm

private theorem knot_pair_mem_of_seg : ∀ (segs : List Seg), checkSegsChain segs = true →
    ∀ s ∈ segs, (s.1, s.2.2.1) ∈ segs.map (fun u => (u.1, u.2.2.1)) ++ [(D, 0)] ∧
                (s.2.1, s.2.2.2.1) ∈ segs.map (fun u => (u.1, u.2.2.1)) ++ [(D, 0)] := by
  intro segs; induction segs with
  | nil => intro _ _ hs; cases hs
  | cons u us ih =>
    intro hch s hs; rcases List.mem_cons.mp hs with rfl | hs'
    · refine ⟨List.mem_append_left _ (List.mem_map_of_mem (List.mem_cons_self ..)), ?_⟩
      cases us with
      | nil =>
        simp only [checkSegsChain, Bool.and_eq_true, beq_iff_eq] at hch
        rcases s with ⟨a, b, y0, y1, m⟩; simp only at hch ⊢; rw [hch.1, hch.2]; simp
      | cons v vs =>
        simp only [checkSegsChain, Bool.and_eq_true, beq_iff_eq] at hch
        apply List.mem_append_left
        have hmem : (v.1, v.2.2.1) ∈ (s :: v :: vs).map (fun x => (x.1, x.2.2.1)) :=
          List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rcases s with ⟨a, b, y0, y1, m⟩; rcases v with ⟨a2, b2, y0', y1', m2⟩
        simp only at hch hmem ⊢; rw [hch.1.1.1, hch.1.1.2]; exact hmem
    · have hch' : checkSegsChain us = true := by cases us with | nil => cases hs' | cons v vs => simp only [checkSegsChain, Bool.and_eq_true] at hch; exact hch.2
      have ⟨h1, h2⟩ := ih hch' s hs'
      have lift : ∀ x, x ∈ us.map (fun u => (u.1, u.2.2.1)) ++ [(D, 0)] → x ∈ (u :: us).map (fun u => (u.1, u.2.2.1)) ++ [(D, 0)] := fun x hx => by
        simp only [List.mem_append, List.map_cons, List.mem_cons] at hx ⊢
        rcases hx with h | h
        · left; right; exact h
        · right; exact h
      exact ⟨lift _ h1, lift _ h2⟩

theorem seg_endpoints_in_knotList {s : Seg} (hs : s ∈ hTree.toSegs) :
    (s.1, s.2.2.1) ∈ knotList ∧ (s.2.1, s.2.2.2.1) ∈ knotList := by
  have hk := knot_list_cert; unfold checkKnotList at hk; simp only [beq_iff_eq] at hk
  have hch : checkSegsChain hTree.toSegs = true := by
    have htp := tree_props_cert; unfold checkTreeProps at htp
    revert htp; generalize hTree.toSegs = segs; intro htp
    cases segs with | nil => simp at htp | cons s0 rest => simp only [Bool.and_eq_true] at htp; exact htp.2.1.2
  rw [hk]; exact knot_pair_mem_of_seg hTree.toSegs hch s hs

theorem unscale_pos {S lhs rhs : Rat} (hS : 0 < S) (h : lhs * S ≤ rhs * S) : lhs ≤ rhs := by
  by_cases hle : lhs ≤ rhs
  · exact hle
  · exfalso; have := Rat.mul_lt_mul_of_pos_right (show rhs < lhs by grind) hS; grind

theorem segLine_affine (s : Seg) (x y lam : Rat) :
    segLine s ((1 - lam) * x + lam * y) = (1 - lam) * segLine s x + lam * segLine s y := by
  rcases s with ⟨a, b, y0, y1, m⟩; unfold segLine
  have hS : (Sh : Rat) ≠ 0 := by unfold Sh; decide
  have hD : (D : Rat) ≠ 0 := by unfold D; decide
  have hSD : (Sh : Rat) * (D : Rat) ≠ 0 := by grind
  apply rat_mul_right_cancel hSD; rw [Rat.div_mul_cancel hSD]
  have hx := Rat.div_mul_cancel (a := ((y0 : Rat) * ((b : Rat) - x * (D : Rat)) + (y1 : Rat) * (x * (D : Rat) - (a : Rat))) * (m : Rat)) hSD
  have hy := Rat.div_mul_cancel (a := ((y0 : Rat) * ((b : Rat) - y * (D : Rat)) + (y1 : Rat) * (y * (D : Rat) - (a : Rat))) * (m : Rat)) hSD
  grind

theorem h_comp_affine_concave {α β a b : Rat}
    (h0 : ∀ x, a ≤ x → x ≤ b → 0 ≤ α * x + β) (h1 : ∀ x, a ≤ x → x ≤ b → α * x + β ≤ 1)
    {x y lam : Rat} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : a ≤ y) (hy2 : y ≤ b) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    (1 - lam) * h (α * x + β) + lam * h (α * y + β) ≤ h (α * ((1 - lam) * x + lam * y) + β) := by
  have heq : (1 - lam) * (α * x + β) + lam * (α * y + β) = α * ((1 - lam) * x + lam * y) + β := by grind
  rw [← heq]; exact h_concave (h0 x hx1 hx2) (h1 x hx1 hx2) (h0 y hy1 hy2) (h1 y hy1 hy2) hl0 hl1

end SplineBridge
