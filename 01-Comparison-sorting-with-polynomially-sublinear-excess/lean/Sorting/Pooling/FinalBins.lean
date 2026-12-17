module

public import Sorting.Pooling.Joint

@[expose] public section

/-!
# Merging length tags into the common final cells
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical

variable {Z b h δ : ℝ} {a : Label h 6} {p : Pt δ} {v : Link h δ}

def ValidLength (Z b : ℝ) (a : Label h 6) (p : Pt δ) :=
  p ∈ domain δ ∧ a.2.2.2 ∈ lengths Z b h a.2.1 p

def Present (Z b δ : ℝ) (a : Label h 6) : Prop :=
  a.1 ∈ mixed ∧ a.2.2.1 ∈ core h ∧ ∃ p : Pt δ, ValidLength Z b a p

def sourceTile (s : Bool) (v : Link h δ) (l : Pt (width h)) : Label h 6 :=
  (v.1,s,v.2.1,l)

namespace Curve
variable (t : Curve Z b h δ)

def which (t : Curve Z b h δ) (a : Label h 6) : Pt δ :=
  if hh : ∃ p : Pt δ, ValidLength Z b a p then Classical.choose hh else Pt.origin t.dp
def assign (t : Curve Z b h δ) (a : Label h 6) : Bool × Link h δ :=
  (a.2.1,a.1,a.2.2.1,t.which a)
def collect (t : Curve Z b h δ) (a : Label h 6) (u : Bool × Link h δ) :=
  if Present Z b δ a ∧ t.assign a = u then (1:ℝ) else 0

theorem which_ok (ha : Present Z b δ a) : ValidLength Z b a (t.which a) := by
  rw [which,dite_eq_left ha.2.2]
  exact Classical.choose_spec _

theorem hits {s : Bool} {l : Pt (width h)} (hv : v ∈ links h δ)
    (hl : l ∈ lengths Z b h s v.2.2) :
    t.collect (sourceTile s v l) (s,v) = 1 := by
  simp only [links,mem_product] at hv
  have hu : Present Z b δ (sourceTile s v l) :=
    ⟨hv.1,hv.2.1,v.2.2,hv.2.2,hl⟩
  obtain ⟨h₁,h₂⟩ := t.which_ok hu
  have he := t.unambiguous h₁ hv.2.2 h₂ hl
  rw [collect,ite_eq_left ⟨hu,by rw [assign,he];rfl⟩]

theorem collect_kernel : Kernel t.collect := by
  intro a
  refine ⟨fun v => by rw [collect];split <;> simp,?_⟩
  have hh : ∑ v, t.collect a v ≤ ∑ v, if t.assign a = v then (1:ℝ) else 0 := by
    apply sum_le_sum
    intro v _
    unfold collect
    split
    next he => rw [ite_eq_left he.2]
    next => split <;> simp
  exact hh.trans (by simp)

include t in
theorem lower_share (hv : v ∈ links h δ) (s : Bool) :
    share v ≤ ∑ l ∈ lengths Z b h s v.2.2, quotaAt Z 6 (sourceTile s v l) := by
  simp only [links,mem_product] at hv
  have hc := core_valid hv.2.1
  have hs := t.strip_sum hv.2.2 s
  have hp : 0 ≤ portion v.2.2 := div_nonneg t.dp.le (by
    linarith only [(t.domain_bounds hv.2.2).1,t.dp])
  have hd := mul_le_mul (coeff_range (show 6 ≤ 6 by decide)).1
    hs (mul_nonneg (by norm_num) hp) (by linarith only [(coeff_range (show 6 ≤ 6 by decide)).1])
  have hh := mul_le_mul_of_nonneg_left hd
    (mul_nonneg (pow_nonneg prob_pos.le 6) (mul_nonneg t.hp.le hc.unit.1))
  apply le_trans _ (le_of_eq (b := ∑ l ∈ lengths Z b h s v.2.2,
    quotaAt Z 6 (sourceTile s v l)) (a := prob^6*(h*field 6 v.2.1.x)*(coeff 6*
      ∑ l ∈ lengths Z b h s v.2.2, width h * weight s Z l.x)) ?_)
  · unfold share portion
    linarith only [hh]
  · rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro l hl
    have ho : On Z 6 (sourceTile s v l).2 := ⟨hc,(t.positions hv.2.2 hl).1⟩
    rw [quotaAt,goal,ite_eq_left ho,target]
    dsimp only [sourceTile]
    ring

theorem covers : demand h δ ≤ move (quotaAt Z 6) t.collect := by
  rintro ⟨s,v⟩
  have hn := t.toSetup.quota_nn (by decide : 6 ≤ 6)
  change (if v ∈ links h δ then share v else 0) ≤ _
  split
  next hv =>
    apply (t.lower_share hv s).trans
    apply t.collect_kernel.lower hn _ (sourceTile s v)
    · exact fun _ _ _ _ he => congrArg (fun x : Label h 6 => x.2.2.2) he
    · intro l hl
      rw [t.hits hv hl,mul_one]
  next => exact move_nn t.collect_kernel hn _

end Curve

end
end Sorting.Pooling.Fold
