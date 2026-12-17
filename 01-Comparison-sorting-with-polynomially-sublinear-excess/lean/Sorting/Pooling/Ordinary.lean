module

public import Sorting.Pooling.Six

@[expose] public section

/-!
# An invariant for the three searches before the first pivot comparison
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open scoped Classical
open Fold Gear
namespace Program
variable {Z B M h σ C : ℝ} (q : Program Z B M h σ)
  {I Ω Q : Type} {f : Ω → Q → Bool} {g : I → Ω → ℝ} {P : Ω → Prop} {ω : Ω}
  {j d e : ℕ}

variable {A D : Type} {v : Finset I} {x : Lot I A} {y : Lot I D}

def Holds (q : Program Z B M h σ) (v : Finset I) (ω : Ω) (g : I → Ω → ℝ)
    (x : Lot I A) :=
  Proper B g ω x.z ∧ x.v = ∅ ∧ Disjoint x.u v ∧ Reserve q.r.H q.r.G (q.N/10000) v x.z

theorem retain (hv : q.Holds v ω g x) (hy : x.Retained y) (hp : Proper B g ω y.z) :
    q.Holds v ω g y := by
  obtain ⟨_,he,hd,hr⟩ := hv
  obtain ⟨hu,ht,_,_,hs⟩ := hy
  rw [he] at ht hs
  exact ⟨hp,subset_empty.mp ht,disjoint_of_subset_left hu hd,hr.keep Subset.rfl
    (fun i hi => hs i (disjoint_right.mp hd hi) (notMem_empty _)) (by linarith)⟩

variable [Fintype A] [Fintype I]

def Earn (q : Program Z B M h σ) (v : Finset I) (g : I → Ω → ℝ)
    (p : A → Span → Prop) (m : A → ℝ) (c : ℝ) (ω : Ω) (x : Lot I A) (d : ℕ) :=
  q.Holds v ω g x ∧ x.has p ∧ x.counts ≤ M • m ∧
    (d:ℝ)+total B x.z+q.r.price*loss (M • m-x.counts) ≤ B*M+c*(B*M)

omit [Fintype A] in
def First (q : Program Z B M h σ) (v : Finset I) (g : I → Ω → ℝ) :=
  q.Earn v g (Tagged Pt.x q.δ) q.s.base (1145/10^6)

omit [Fintype A] in
def Second (q : Program Z B M h σ) (v : Finset I) (g : I → Ω → ℝ) :=
  q.Earn v g (Begun q.δ) q.s.second (1424/10^6)

omit [Fintype A] in
theorem first_gain (hm : (Fintype.card I:ℝ) = M) {u : Finset I} {z : I → Span}
    {y : Lot I (Pt h)}
    (hu : (u.card:ℝ)+q.N = M) (hx : q.Holds v ω g (raw u z))
    (hc : (d:ℝ)+total B z ≤ B*M+34/10^6*(B*M))
    (hy : (draw q.outer q.mp.le q.sp).Done (raw u z) g (smallGroup (Tourney.size q.J)) ω y e) :
    q.First v g ω y (d+e) := by
  have ht : (u.card:ℝ) ≤ M := (Nat.cast_le.mpr (card_le_univ _)).trans_eq hm
  have he := draw_cost q.first hm ht hy
  refine ⟨q.retain hx hy.2.1 hy.1,hy.2.2.1,hy.2.2.2.1,?_⟩
  have ha := mul_le_mul q.rate ht (Nat.cast_nonneg _) (by have := q.r.bp;positivity)
  have hv := mul_le_mul q.r.price_le (show M-u.card ≤ M/10^10 by linarith only [hu,q.few])
    (sub_nonneg.mpr ht) q.r.bp.le
  rw [Nat.cast_add]
  change (d:ℝ)+e+total B y.z+q.r.price*loss (M • Fold.distribute q.s.outer id-y.counts) ≤ _
  linarith only [he,ha,hv,hc,q.pay]

end Program

end
end Sorting.Pooling
