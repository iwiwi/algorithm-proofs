module

public import Sorting.Box
public import Sorting.Game

@[expose] public section

/-!
# Biased attempts to separate a pair

The first cut has bias v, the second has bias 2v.
A block ends at its first failure. Accounting uses natural logarithms until
the end of a block.
-/

namespace Sorting
noncomputable section

def logCost (d : ℕ) (V W : ℝ) := d*Real.log 2 + Real.log W - Real.log V

theorem logCost_add (d e : ℕ) (U V W : ℝ) :
    logCost (d+e) U W = logCost d U V + logCost e V W := by
  unfold logCost
  rw [Nat.cast_add]
  ring

theorem logCost_bits (d : ℕ) (U V : ℝ) :
    (d:ℝ) + lg V - lg U = logCost d U V / Real.log 2 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [logCost,lg,lg,Real.logb,Real.logb]
  field_simp

theorem cost_prod {U V : ℝ} (hU : 0 < U) (hV : 0 < V) {p : ℝ} (h : V = p*U) :
    logCost 1 U V ≤ 2*p-1 := by
  have hp : 0 < p := pos_of_mul_pos_left (h ▸ hV) hU.le
  rw [logCost,Nat.cast_one,one_mul,h,Real.log_mul hp.ne' hU.ne']
  have hs := Real.log_le_sub_one_of_pos (show 0 < 2*p by positivity)
  rw [Real.log_mul (by norm_num) hp.ne'] at hs
  linarith

namespace Box

structure Retain (A B : Box) (K : ℝ) : Prop where
  sub : B.Inside A
  left : A.wx ≤ K*B.wx
  right : A.wy ≤ K*B.wy

variable {A B C : Box} {K L : ℝ}

theorem Retain.trans (h : A.Retain B K) (h' : B.Retain C L) (hK : 0 ≤ K) :
    A.Retain C (K*L) :=
  ⟨h'.sub.trans h.sub,
    h.left.trans ((mul_le_mul_of_nonneg_left h'.left hK).trans_eq (mul_assoc _ _ _).symm),
    h.right.trans ((mul_le_mul_of_nonneg_left h'.right hK).trans_eq (mul_assoc _ _ _).symm)⟩

theorem Retain.mono (h : A.Retain B K) (hK : K ≤ L) : A.Retain B L :=
  ⟨h.sub,h.left.trans (mul_le_mul_of_nonneg_right hK B.wxp.le),
    h.right.trans (mul_le_mul_of_nonneg_right hK B.wyp.le)⟩

theorem Retain.flip (h : A.Retain B K) : A.flip.Retain B.flip K :=
  ⟨B.flip_inside h.sub,by simpa only [flip_wx] using h.right,by simpa only [flip_wy] using h.left⟩

theorem Retain.of_area (h : B.Inside A) (hv : 2/5*A.area ≤ B.area) : A.Retain B 5 := by
  obtain ⟨hx,hy⟩ := h.widths (by norm_num) hv
  exact ⟨h,by linarith,by linarith⟩

variable {Ω Q : Type} {f : Ω → Q → Bool} {P : Ω → Prop} {x y : Ω → ℝ} {v : ℝ}

/-- For a quantile retaining at most 3/5 of the area in the upper
rectangle, its left endpoint already clears 3/5 of the y projection.
The extremal geometry is a right triangle. -/
theorem clear {t : ℝ} (ht : A.xl < t ∧ t < A.xu)
    (h : (A.upper t ht).area ≤ 3/5*A.area) : A.yl + 3/5*A.wy ≤ t := by
  by_contra! he
  have hq : t ≤ A.yu := by unfold wy at he; linarith only [he,A.ylt]
  have hp := pow_le_pow_left₀ (sub_nonneg.mpr (A.low.trans ht.1.le))
    (show t-A.yl ≤ 3/5*A.wy by linarith only [he]) 2
  have hy := mul_nonneg (sub_nonneg.mpr A.high) A.wyp.le
  have hw := pow_pos A.wyp 2
  have hl := area_split ht
  simp only [area,wx,wy,overlap,upper,lower,min_eq_right hq,
    max_eq_left (sub_nonneg.mpr hq),max_eq_left (sub_nonneg.mpr ht.1.le)] at hl h
  unfold wy at hp hy hw
  linarith only [h,hl,hp,hy,hw,sq_nonneg (A.xl-A.yl)]

/-- One trial aiming for a large value of x. -/
theorem trial (cx : Cuts f P x) (hP : ∀ ω, P ω → A.Has (x ω) (y ω))
    (hv : 0 < v) (hv' : v ≤ 1/5) :
    Game f P (fun ω (B : Box) d => B.Has (x ω) (y ω) ∧ A.Retain B 5 ∧ d = 1 ∧
      (logCost d A.area B.area ≤ -v ∨
        (logCost d A.area B.area ≤ v ∧ B.wx ≤ (3/5)*A.wx ∧ B.xu = A.xu ∧ B.yl = A.yl ∧
        B.yl + 3/5*B.wy ≤ B.xl))) := by
  obtain ⟨t,ht,hu,hl,hw⟩ := A.quantile (p := (1+v)/2) (by linarith) (by linarith)
  apply cx.test t
  · have hc := cost_prod A.ap (A.upper t ht).ap hu
    have hr := Retain.of_area (upper_sub ht) (by
      rw [hu]
      exact mul_le_mul_of_nonneg_right (by linarith) A.ap.le)
    apply Game.done (A.upper t ht)
    intro ω h
    exact ⟨upper_has ht (hP ω h.1) h.2,hr,rfl,Or.inr ⟨by simpa using
      (show logCost 1 A.area (A.upper t ht).area ≤ v by linarith),
      hw.trans (mul_le_mul_of_nonneg_right (by linarith) A.wxp.le),rfl,rfl,
      clear (A := A) (t := t) ht (hu.trans_le (mul_le_mul_of_nonneg_right (by linarith) A.ap.le))⟩⟩
  · have hc := cost_prod A.ap (A.lower t ht).ap hl
    have hr := Retain.of_area (lower_sub ht) (by
      rw [hl]
      exact mul_le_mul_of_nonneg_right (by linarith) A.ap.le)
    apply Game.done (A.lower t ht)
    intro ω h
    exact ⟨lower_has ht (hP ω h.1) h.2,hr,rfl,Or.inl (show logCost 1 _ _ ≤ -v by linarith)⟩

theorem trial_y (cy : Cuts f P y) (hP : ∀ ω, P ω → A.Has (x ω) (y ω))
    (hv : 0 < v) (hv' : v ≤ 1/5) :
    Game f P (fun ω (B : Box) d => B.Has (x ω) (y ω) ∧ A.Retain B 5 ∧ d = 1 ∧
      (logCost d A.area B.area ≤ -v ∨
        (logCost d A.area B.area ≤ v ∧ B.wy ≤ 3/5*A.wy ∧ B.yl = A.yl))) := by
  apply (trial cy.neg (A := A.flip) (y := fun ω => -x ω)
    (fun ω h => A.flip_has (hP ω h)) hv hv').ret (fun B _ => B.flip)
  intro ω _ B d hb
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hb
  refine ⟨?_,?_,h₃,?_⟩
  · simpa using B.flip_has h₁
  · simpa using h₂.flip
  · rw [flip_area,flip_wy]
    rw [flip_area,flip_wx] at h₄
    rcases h₄ with h|⟨h,hb,hu,_⟩
    · exact Or.inl h
    · right
      exact ⟨h,hb,by simp only [flip] at hu ⊢;linarith only [hu]⟩

theorem ln2_le : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem block (cx : Cuts f P x) (cy : Cuts f P y) (hP : ∀ ω, P ω → A.Has (x ω) (y ω))
    (hv : 0 < v) (hv' : v ≤ 1/10) :
    Game f P (fun ω (B : Box) d => B.Has (x ω) (y ω) ∧ A.Retain B 25 ∧ d ≤ 2 ∧
      ((d:ℝ) + lg B.area - lg A.area ≤ -v ∨
        ((d:ℝ) + lg B.area - lg A.area ≤ 6*v ∧ B.Separate))) := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hfail (B : Box) (d : ℕ) (h : logCost d A.area B.area ≤ -v) :
      (d:ℝ) + lg B.area - lg A.area ≤ -v := by
    rw [logCost_bits,div_le_iff₀ hp]
    linarith only [h, mul_le_mul_of_nonneg_left ln2_le hv.le]
  apply (trial cx hP hv (by linarith)).bind
  intro B d
  by_cases h : logCost d A.area B.area ≤ -v
  · apply Game.done B
    intro ω hw
    exact ⟨hw.2.1,hw.2.2.1.mono (by norm_num),by have := hw.2.2.2.1;omega,Or.inl (hfail B d h)⟩
  have hv2 : 0 < 2*v := by positivity
  apply Game.mono (trial_y (cy.restrict (fun _ h => h.1))
    (A := B) (x := x) (fun _ h => h.2.1) hv2 (by linarith)) (fun _ h => h)
  intro ω hω C e hc
  obtain ⟨_,_,hr,hd,he⟩ := hω
  obtain ⟨hmem,hw,hk,ha⟩ := hc
  obtain ⟨hcost,_,_,_,hkey⟩ := he.resolve_left h
  refine ⟨hmem,(hr.trans hw (by norm_num)).mono (by norm_num),by omega,?_⟩
  rcases ha with h'|⟨h',hc',hl'⟩
  · left
    apply hfail
    rw [logCost_add d e A.area B.area C.area]
    linarith
  · right
    constructor
    · rw [logCost_bits,div_le_iff₀ hp,logCost_add d e A.area B.area C.area]
      linarith only [hcost,h', mul_le_mul_of_nonneg_left ln2_half hv.le]
    · have hx := hw.sub.1
      unfold wy at hc' hkey
      exact (show C.yu ≤ C.xl by linarith only [hx,hc',hl',hkey])

end Box
end
end Sorting
