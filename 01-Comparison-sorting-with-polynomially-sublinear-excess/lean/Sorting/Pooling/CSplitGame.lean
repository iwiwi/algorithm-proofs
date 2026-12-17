module

public import Sorting.Pooling.CSubdivide

@[expose] public section

/-!
# An actual game giving the amortized estimate on every outcome
-/

namespace Sorting.Crown
open Tourney (Band size size_pos)
open Pooling (work work_zero blocks_le Isolated)
open Finset

noncomputable section

variable {Ω Q : Type} {f : Ω → Q → Bool} {P : Ω → Prop} {x y : Ω → ℝ}

theorem split_keep {U : Box} {q w : ℝ}
    (cx : Cuts f P x) (cy : Cuts f P y) (hP : ∀ ω, P ω → U.Has (x ω) (y ω)) (hq : 0 < q) (hw : 0 ≤ w) :
    Game f P (fun ω (out : Box × ℕ) n =>
      out.1.Has (x ω) (y ω) ∧ Isolated U out.1 q w (Box.fuel q) out.2 n ∧
      (U.Separate → out.1 = U)) := by
  by_cases hs : U.Separate
  · apply Game.done (U,0)
    intro ω hw
    refine ⟨hP ω hw,⟨Nat.zero_le _,le_rfl,⟨U.inside_refl,by simp,by simp⟩,?_⟩,fun _ => rfl⟩
    rw [Nat.cast_zero,zero_add,← U.area_sep hs,sub_self,zero_add,work_zero,mul_zero]
    linarith
  · exact (Pooling.isolate cx cy hP hq hw).mono (fun _ h => h)
      (fun _ _ _ _ h => ⟨h.1,h.2,fun h' => (hs h').elim⟩)

variable {A B D : Band} {U V : Box} {j i d n : ℕ} {L r b β E : ℝ} {F : ℕ → ℝ}

structure Small (L r b β : ℝ) : Prop where
  lp : 0 < L
  rp : 0 ≤ r
  bp : 0 < b
  wp : 0 ≤ β

def price (A : Band) (j : ℕ) (L β : ℝ) := lg (A.vol j) + β * bank A j L
def rate (A : Band) (j : ℕ) (L r β : ℝ) := β*speed A j L + 2*r
def extra (j : ℕ) (b r : ℝ) := 12*b + r*(19+bits j)

theorem rate_nn (A : Band) (j : ℕ) (h : Small L r b β) : 0 ≤ rate A j L r β :=
  add_nonneg (mul_nonneg h.wp (speed_nn A j h.lp)) (mul_nonneg (by norm_num) h.rp)

theorem bin_cost (h : Reward (bins j) F E) (hi : i < bins j)
    {Z V : ℝ} (hp : 0 < V) (he : Z = Reward.mass (bins j) F i * V) :
    (bits j : ℝ) + lg Z ≤ lg V + F i - mean (bins j) F := by
  have hm : 0 < Reward.mass (bins j) F i := sub_pos.mpr (h.strict hi)
  have hc := h.cost hi
  rw [lg_mul h.cast_pos hm,bins_cast,lg_two_pow] at hc
  rw [he,lg_mul hm hp]
  linarith only [hc]

theorem split_cost (hs : Small L r b β) (hr : Reward (bins j) F E) (hi : i < bins j)
    (h : Slice A j U)
    (harea : U.area = Reward.mass (bins j) F i * (A.parent j).area)
    (hc : Isolated U V b (rate A j L r β) (Box.fuel b) d n) :
    (1+r)*(1 + ((bits j+n:ℕ):ℝ)) + price (extract j V.xs) j L β + price (extract j V.ys) j L β ≤
      price A (j+1) L β + F i - mean (bins j) F + extra j b r := by
  have hg := mul_le_mul_of_nonneg_left ((extract_retention h hc.keep).charge hs.lp) hs.wp
  have hh := hc.cost
  have hd : (n:ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast hc.depth
  have hu := mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left
    (blocks_le d) (by norm_num))) hs.rp
  have he := bin_cost hr hi (A.parent j).ap harea
  have hv : lg 2 = 1 := Real.logb_self_eq_one (by norm_num)
  rw [A.parent_area,lg_div (A.vp _) (by norm_num),hv] at he
  obtain ⟨hx,hy⟩ := h.nonneg hc.keep.sub
  rw [lg_mul V.wxp V.wyp] at hh
  simp only [price,extra,(extract_spec j V.xs hx).2.2.1,
    (extract_spec j V.ys hy).2.2.1,Box.xs_len,Box.ys_len,Nat.cast_add]
  unfold rate at hh
  linarith only [hh,he,hg,hu]

def centerPow (A : Band) (j : ℕ) : ℝ := (A.power j).center

def Regular (A : Band) (j : ℕ) (F : ℕ → ℝ) (i : ℕ) : Prop :=
  Reward.edge (bins j) F (i+1)*centerPow A j ≤ A.lo^size j

def Precise (A B D : Band) (j : ℕ) (F : ℕ → ℝ) (i : ℕ) : Prop :=
  B = A ∧ D.lo^size j = Reward.edge (bins j) F i*centerPow A j ∧
    D.hi^size j = Reward.edge (bins j) F (i+1)*centerPow A j

theorem exact_output (hr : Reward (bins j) F E) (hi : i < bins j)
    (h : Slice A j U) (hv : V.Inside U)
    (hl : U.yl = (A.power j).quant (Reward.edge (bins j) F i))
    (hu : U.yu = (A.power j).quant (Reward.edge (bins j) F (i+1)))
    (hs : U.Separate → V = U) (hreg : Regular A j F i) :
    Precise A (extract j V.xs) (extract j V.ys) j F i := by
  have h₁ := hr.edge_bounds hi.le
  have h₂ := hr.edge_bounds hi
  have h' := (mul_le_mul_of_nonneg_right (hr.strict hi).le (A.power j).center_pos.le).trans hreg
  have ha := hl.trans ((A.power j).exact_quant h₁.1 h₁.2 h')
  have hb := hu.trans ((A.power j).exact_quant h₂.1 h₂.2 hreg)
  have hle : U.yu ≤ A.lo^size j := hb.le.trans hreg
  have hx : U.xl = A.lo^size j := h.bottom.trans (max_eq_left (U.ylt.le.trans hle))
  have he := hs (hle.trans hx.ge)
  obtain ⟨_,hy⟩ := h.nonneg hv
  have hy' := extract_spec j V.ys hy
  have hpow : V.xs = (A.power j).val := by
    rw [he]
    exact Span.mk.injEq _ _ _ _ _ _ |>.mpr ⟨hx,h.top⟩
  exact ⟨by rw [hpow,extract_power],hy'.2.1.trans (he.symm ▸ ha : V.yl = _),
    hy'.1.trans (he.symm ▸ hb : V.yu = _)⟩

structure Split (A : Band) (j : ℕ) (F : ℕ → ℝ) (L r b β : ℝ)
    (i : ℕ) (B D : Band) (d : ℕ) : Prop where
  valid : i < bins j
  capX : B.hi ≤ A.hi
  capY : D.hi ≤ A.hi
  precise : Regular A j F i → Precise A B D j F i
  cost : (1+r)*(1 + (d:ℝ)) + price B j L β + price D j L β ≤
    price A (j+1) L β + F i - mean (bins j) F + extra j b r

theorem split_game (cx : Cuts f P x) (cy : Cuts f P y)
    (hP : ∀ ω, P ω → A.Has (x ω) ∧ 0 ≤ y ω ∧ y ω ≤ x ω)
    (hs : Small L r b β) (hr : Reward (bins j) F E) :
    Game f P (fun ω (out : ℕ × Band × Band) d =>
      out.2.1.Has (x ω) ∧ out.2.2.Has (y ω) ∧ Split A j F L r b β out.1 out.2.1 out.2.2 d) := by
  have hx (ω) (h : P ω) := (hP ω h).2.1.trans (hP ω h).2.2
  have hy (ω) (h : P ω) := (hP ω h).2.1
  have cx' := cx.power hx j
  have cy' := cy.power hy j
  have hg ω h := A.parent_has j (hP ω h).1 (hy ω h) (hP ω h).2.2
  apply (strip_game (A := A.power j) cy' (X := fun ω => x ω^size j) hg hr).bind
  rintro ⟨i,U⟩ e
  apply Game.ret (split_keep (cx'.restrict (fun _ h => h.1))
    (cy'.restrict (fun _ h => h.1)) (U := U) (fun _ h => h.2.2.2.1) hs.bp (rate_nn A j hs))
    (fun out _ => (i,extract j out.1.xs,extract j out.1.ys))
  rintro ω ⟨hp,hi,rfl,_,hsub,ht,hb,hl,hu,harea⟩ ⟨V,d⟩ n ⟨hh,hsep,he⟩
  have h := slice_of_mass (A := A) hr hi hsub ht hb harea
  obtain ⟨h₁,h₂⟩ := h.nonneg hsep.keep.sub
  have hh' := (extract_retention h hsep.keep)
  refine ⟨(extract_spec j V.xs h₁).2.2.2 _ (hx ω hp) hh.proj.1,
    (extract_spec j V.ys h₂).2.2.2 _ (hy ω hp) hh.proj.2,
    hi,(pow_le_pow_iff_left₀ (extract j V.xs).hp.le A.hp.le (size_pos j).ne').mp hh'.bx,
    (pow_le_pow_iff_left₀ (extract j V.ys).hp.le A.hp.le (size_pos j).ne').mp hh'.dy,exact_output hr hi h hsep.keep.sub hl hu he,
    split_cost hs hr hi h harea hsep⟩

end
end Sorting.Crown
