module

public import Sorting.Bins
public import Sorting.Retention

@[expose] public section

/-!
# Searching the next tournament loser

In power coordinates x ranges from l to u and y ranges from zero to x.
The exact lower cumulative area for y has one quadratic piece.
-/

namespace Sorting.Tourney.Band
noncomputable section

variable (A : Band) {x y p q : ℝ}

def triangle : Box := ⟨A.lo,A.hi,0,A.hi,A.proper,A.hp,A.nnlo,le_rfl⟩
def cdf (y : ℝ) := y*A.len - (max (y-A.lo) 0)^2/2

@[simp] theorem total_zero : A.cdf 0 = 0 := by
  rw [cdf,max_eq_right (sub_nonpos.mpr A.nnlo)]
  ring

theorem total_hi : A.cdf A.hi = A.triangle.area := by
  simp only [cdf,len_eq,triangle,Box.area,Box.overlap,Box.wx,Box.wy]
  ring

theorem total : A.triangle.area = A.len*((A.lo+A.hi)/2) := by
  rw [← A.total_hi,cdf,max_eq_left (sub_nonneg.mpr A.proper.le),len_eq]
  ring

def strip (x y : ℝ) (_hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ A.hi) : Box :=
  ⟨max A.lo x,A.hi,x,y,max_lt A.proper (hxy.trans_le hy),hxy,le_max_right _ _,hy⟩

theorem strip_sub {hx : 0 ≤ x} {hxy : x < y} {hy : y ≤ A.hi} :
    (A.strip x y hx hxy hy).Inside A.triangle :=
  ⟨le_max_left _ _,le_rfl,hx,hy⟩

theorem strip_has {hx : 0 ≤ x} {hxy : x < y} {hy : y ≤ A.hi}
    {X Y : ℝ} (h : A.triangle.Has X Y) (hl : x ≤ Y) (hu : Y ≤ y) :
    (A.strip x y hx hxy hy).Has X Y :=
  ⟨max_le h.1 (hl.trans h.2.2.2.2),h.2.1,hl,hu,h.2.2.2.2⟩

theorem strip_area (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ A.hi) :
    (A.strip x y hx hxy hy).area = A.cdf y - A.cdf x := by
  simp only [strip,Box.area,Box.wx,Box.wy,Box.overlap,cdf,len_eq]
  rcases le_total x A.lo with h|h
  · rw [max_eq_left h,max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right h,max_eq_left (sub_nonneg.mpr hxy.le),
      max_eq_left (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr (h.trans hxy.le))]
    ring

theorem cdf_lt (hx : 0 ≤ x) (hy : y ≤ A.hi) (hxy : x < y) : A.cdf x < A.cdf y := by
  rw [← sub_pos,← A.strip_area hx hxy hy]
  exact Box.ap _

theorem cdf_exists (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ y : ℝ, (0 ≤ y ∧ y ≤ A.hi) ∧ A.cdf y = p*A.triangle.area := by
  have hc : Continuous A.cdf := by unfold cdf;fun_prop
  have hv := A.triangle.ap
  exact intermediate_value_Icc A.hp.le hc.continuousOn
    (show p*A.triangle.area ∈ Set.Icc (A.cdf 0) (A.cdf A.hi) by
      rw [A.total_zero,A.total_hi]
      exact ⟨mul_nonneg hp hv.le,mul_le_of_le_one_left hv.le hp'⟩)

def quant (p : ℝ) := if h : 0 ≤ p ∧ p ≤ 1 then
    Classical.choose (A.cdf_exists h.1 h.2)
  else 0

theorem quant_spec (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (0 ≤ A.quant p ∧ A.quant p ≤ A.hi) ∧ A.cdf (A.quant p) = p*A.triangle.area := by
  rw [quant,dite_eq_left (show 0 ≤ p ∧ p ≤ 1 from ⟨hp,hp'⟩)]
  exact Classical.choose_spec (A.cdf_exists hp hp')

theorem quant_lt (hp : 0 ≤ p) (hq : q ≤ 1) (h : p < q) : A.quant p < A.quant q := by
  obtain ⟨h₁,he⟩ := A.quant_spec hp (h.le.trans hq)
  obtain ⟨h₂,hf⟩ := A.quant_spec (hp.trans h.le) hq
  have hh : A.cdf (A.quant p) < A.cdf (A.quant q) := by
    rw [he,hf];exact mul_lt_mul_of_pos_right h A.triangle.ap
  rcases lt_trichotomy (A.quant p) (A.quant q) with h'|h'|h'
  · exact h'
  · exact False.elim (hh.ne (congrArg _ h'))
  · exact False.elim ((A.cdf_lt h₂.1 h₁.2 h').asymm hh)

@[simp] theorem quant_zero : A.quant 0 = 0 := by
  obtain ⟨h,he⟩ := A.quant_spec le_rfl zero_le_one
  rw [zero_mul] at he
  exact h.1.eq_or_lt.elim Eq.symm (fun hh => ((A.cdf_lt le_rfl h.2 hh).ne (A.total_zero.trans he.symm)).elim)

@[simp] theorem quant_one : A.quant 1 = A.hi := by
  obtain ⟨h,he⟩ := A.quant_spec zero_le_one le_rfl
  rw [one_mul,← A.total_hi] at he
  exact h.2.eq_or_lt.elim id (fun hh => ((A.cdf_lt h.1 le_rfl hh).ne he).elim)

def center := (A.lo+A.hi)/2

theorem center_pos : 0 < A.center := by unfold center;linarith only [A.nnlo,A.hp]

theorem exact_quant (hp : 0 ≤ p) (hp' : p ≤ 1) (h : p*A.center ≤ A.lo) :
    A.quant p = p*A.center := by
  obtain ⟨hb,he⟩ := A.quant_spec hp hp'
  have hpos := mul_nonneg hp A.center_pos.le
  have hq : A.cdf (p*A.center) = A.cdf (A.quant p) := by
    rw [he,cdf,max_eq_right (sub_nonpos.mpr h),A.total,center]
    ring
  rcases lt_trichotomy (A.quant p) (p*A.center) with h'|h'|h'
  · exact False.elim ((A.cdf_lt hb.1 (h.trans A.proper.le) h').ne hq.symm)
  · exact h'
  · exact False.elim ((A.cdf_lt hpos hb.2 h').ne hq)

variable {A} {j : ℕ} {E : ℝ} {F : ℕ → ℝ}

theorem strip_game {Ω Q : Type} {f : Ω → Q → Bool} {P : Ω → Prop} {X Y : Ω → ℝ}
    (cy : Cuts f P Y) (hP : ∀ ω, P ω → A.triangle.Has (X ω) (Y ω))
    (h : Reward (bins j) F E) :
    Game f P (fun ω (out : ℕ × Box) d => let i := out.1; let U := out.2;
      i < bins j ∧ d = bits j ∧ U.Has (X ω) (Y ω) ∧ U.Inside A.triangle ∧
      U.xu = A.hi ∧ U.xl = max A.lo U.yl ∧
      U.yl = A.quant (Reward.edge (bins j) F i) ∧
      U.yu = A.quant (Reward.edge (bins j) F (i+1)) ∧
      U.area = Reward.mass (bins j) F i * A.triangle.area) := by
  let p := Reward.edge (bins j) F
  let edge (i : ℕ) := A.quant (p i)
  have h₀ : edge 0 = 0 := by simp [edge,p]
  have h₁ : edge (2^bits j) = A.hi := by
    change A.quant (Reward.edge (bins j) F (bins j)) = A.hi
    rw [Reward.edge_last h.count,A.quant_one]
  have hbound (ω : Ω) (hω : P ω) : edge 0 ≤ Y ω ∧ Y ω ≤ edge (2^bits j) := by
    rw [h₀,h₁];exact ⟨(hP ω hω).2.2.1,(hP ω hω).2.2.2.1⟩
  have specs (i) (hi : i ≤ bins j) :=
    A.quant_spec (h.edge_bounds hi).1 (h.edge_bounds hi).2
  have he (i) (hi : i < bins j) : edge i < edge (i+1) :=
    A.quant_lt (h.edge_bounds hi.le).1 (h.edge_bounds hi).2 (h.strict hi)
  let cut (i : ℕ) : Box := if hi : i < bins j then
      A.strip (edge i) (edge (i+1)) (specs i hi.le).1.1 (he i hi) (specs (i+1) hi).1.2
    else A.triangle
  apply (cy.locate (bits j) edge hbound).ret (fun i _ => (i,cut i))
  intro ω hω i d ho
  obtain ⟨hi,hl,hu,hd⟩ := ho
  change i < bins j at hi
  dsimp only [cut]
  rw [dite_eq_left hi]
  refine ⟨hi,hd,A.strip_has (hP ω hω) hl hu,A.strip_sub,rfl,rfl,rfl,rfl,?_⟩
  rw [strip_area,(specs (i+1) hi).2,(specs i hi.le).2,Reward.mass,sub_mul]

end
end Sorting.Tourney.Band
