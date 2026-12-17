module

public import Sorting.Pooling.Begin

@[expose] public section

/-!
# Running the reserve search and proving a quantitative alternative on every path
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

def whole : Span := ⟨0,1,zero_lt_one⟩

theorem raw_whole : Raw () whole := ⟨rfl,rfl⟩

variable [Fintype I] {y : Lot I (Index q.r.H)} {v : Finset I}

theorem whole_fee : total B (fun _ : I => whole) = (Fintype.card I:ℝ)*B := by
  simp [total,raw_whole.fee,Crown.fee,lg]

omit [Fintype I] in
include q in
theorem proper {L : ℝ} {ω' : I → ℝ} (hw : Interior L ω') :
    Proper B (fun (i : I) (w : I → ℝ) => w i/L) ω' (fun _ => whole) := by
  intro i
  have he := hw.2 i
  have ht := he.1.trans he.2
  have hh := (floor_small q.r.bp q.r.tiny).trans
    (show B ≤ 1 by linarith only [q.r.tiny])
  refine ⟨⟨le_rfl,le_rfl,?_⟩,div_nonneg he.1.le ht.le,(div_le_one ht).mpr he.2.le⟩
  simpa only [Crown.floorWidth,whole,Span.len,sub_zero,one_mul] using hh

def Supply (q : Program Z B M h σ) (v : Finset I) (g : I → Ω → ℝ)
    (ω : Ω) (x : Lot I (Index q.r.H)) (d : ℕ) :=
  Proper B g ω x.z ∧ x.u ⊆ v ∧ (∀ i, i ∉ v → Raw () (x.z i)) ∧
  (change B x.z d ≤ -Fintype.card I * Pair.margin B ∨
    ((d:ℝ)+total B x.z ≤ B*M+34/10^6*(B*M) ∧
      Reserve q.r.H q.r.G (q.N/10000) x.u x.z))

theorem supply (hm : (Fintype.card I:ℝ) = M) (hv : v.card = q.N)
    (hy : (draw q.slots (Nat.cast_nonneg q.N) q.sp).Done (raw v (fun _ => whole)) g
      (smallGroup (Tourney.size q.J)) ω y d) :
    q.Supply v g ω y d := by
  refine ⟨hy.1,hy.2.1.1,?_,?_⟩
  · intro i hi
    rw [hy.2.1.2.2.2.2 i hi (notMem_empty _)]
    exact raw_whole
  have hb := draw_cost q.spare hm (Nat.cast_le.mpr hv.le) hy
  rw [hv,whole_fee,hm] at hb
  unfold Crown.error Crown.fund theta at hb
  have he : (d:ℝ)+total B y.z+q.μ*loss
      ((q.N:ℝ) • distribute (bank q.huge) id-y.counts) ≤ B*M+34/10^6*(B*M) := by
    linarith only [hb,q.upper,mul_le_mul_of_nonneg_left q.few q.r.bp.le,q.pay]
  by_cases hh : loss ((q.N:ℝ) • distribute (bank q.huge) id-y.counts) ≤ q.N/2000
  · right
    have hn := mul_nonneg q.slots.pos.le
      (loss_nonneg ((q.N:ℝ) • distribute (bank q.huge) id-y.counts))
    exact ⟨by linarith only [he,hn],reserve q.huge (Nat.cast_pos.mpr q.np) q.slow q.matchSpeed
      hy.2.2.1 hy.2.2.2.1 (by linarith only [hh,Nat.cast_nonneg (α := ℝ) q.N])⟩
  left
  rw [change,hm,Pair.margin]
  unfold total at he
  linarith only [he,q.lower,q.pay,mul_lt_mul_of_pos_left (lt_of_not_ge hh) q.slots.pos]

theorem prepare [DecidableEq I] (hm : (Fintype.card I:ℝ) = M) (hv : v.card = q.N)
    (c : Oracle f P g) (hp : ∀ ω, P ω → Proper B g ω (fun _ => whole)) :
    Game f P (q.Supply v g) := by
  have hf := draw_fits q.slots (Nat.cast_nonneg q.N) q.sp (Nat.cast_le.mpr hv.le)
    (z := fun _ => whole) (fun _ _ => raw_whole)
  have hs := draw_rules q.slots (Nat.cast_nonneg q.N) q.sp c q.gear
    (u := v) (z := fun _ => whole) (fun _ _ => raw_whole) hp
  apply (Process.run hf hs q.gear hp).mono (fun _ h => h)
  exact fun _ _ _ _ hy => q.supply hm hv hy

end Program

end
end Sorting.Pooling
