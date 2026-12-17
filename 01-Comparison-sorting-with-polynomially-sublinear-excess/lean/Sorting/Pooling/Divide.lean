module

public import Sorting.Pooling.SliceEnds

@[expose] public section

/-!
# The pass producing the first population of interval labels
-/

namespace Sorting.Pooling.Fold
open Finset

noncomputable section


open scoped Classical
structure Divide (B a δ γ M σ : ℝ) : Prop where
  bp : 0 < B
  tiny : B ≤ 1/10^40
  ap : 0 < a
  half : a ≤ 1/2
  small : δ ≤ 1/10^6
  close : 6*δ+a ≤ γ
  ml : 0 ≤ M
  sp : 0 < σ

namespace Divide
variable {Z h B a δ γ ρ M σ : ℝ} {s : Setup Z h}
  {r : Divide B a δ γ M σ}
  {I Ω Q : Type} {g : I → Ω → ℝ} {f : Ω → Q → Bool} {P : Ω → Prop}
  {x : Lot I (Start h)} {u : Finset I}

def pass (r : Divide B a δ γ M σ) (s : Setup Z h) (ρ : ℝ) :
    Process (Start h) (Label h 0) where
  B := B
  price := a
  extra := 0
  error := 50*theta*B
  group := 1
  scale := σ
  pp := r.ap.le
  ep := by have := r.bp;unfold theta;positivity
  gp := zero_le_one
  sp := r.sp
  pre := Begun δ
  post := Fits γ ρ
  k := s.parts
  kernel := s.parts_kernel
  plan := M • s.second
  aim := M • quotaAt Z 0
  nn := fun i => mul_nonneg r.ml (s.quota_nn (by decide : 0 ≤ 6) i)
  covers := by
    rw [move_smul]
    exact fun d => mul_le_mul_of_nonneg_left (s.parts_cover d) r.ml

def stop (u _ : Finset I) := u = ∅

theorem mean_value (s : Setup Z h) (a : ℝ) (p : Start h) (w : Label h 0 → ℝ) :
    mean (depth p) (fun j => a*w (init (s.out p j))) =
      a*value w (s.parts p) := by
  rw [Setup.parts,scatter_value,mean,←mul_sum,←mul_sum]
  ring

theorem rules [DecidableEq I] (hx : (r.pass s ρ).Fits x) (c : Oracle f P g)
    (hp : ∀ ω, P ω → Proper B g ω x.z) :
    (r.pass s ρ).Rules x f P g stop := by
  intro u hu _ _ hn w hw
  obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hn
  let p := x.f i
  let z := x.z i
  let F (j : ℕ) := a*w (init (s.out p j))
  have hv : Valid Z p := s.second_valid (Lot.allowed r.ml hx.2.2 (hu hi))
  have hz : Begun δ p z := hx.2.1 i (hu hi)
  have hl : 1/10000 ≤ z.len := by
    linarith only [hv.minLen,(abs_le.mp hz.2).1,r.small]
  have h : Reward (depth p) F a := by
    refine ⟨bins_pos _,r.half,fun j _ => ?_⟩
    exact ⟨mul_nonneg r.ap.le (hw _).1,mul_le_of_le_one_right r.ap.le (hw _).2⟩
  have hg := descend h (show depth p = 2^p.2.2.1.val from rfl) (c.cut i)
    (fun ω hω => (hp ω hω i).2)
  apply hg.ret (fun o _ => ⟨{i},∅,fun _ => o.2,{i},fun _ => init (s.out p o.1)⟩)
  intro ω hω o d ho
  obtain ⟨hm,hj,hs,hw',h₁,h₂,hc⟩ := ho
  have ht := (hp ω hω i).1
  have hw' : z.len ≤ 2^41*o.2.len := by
    apply hw'.trans
    have he : (depth p:ℝ) ≤ 2^40 := bins_le _
    exact mul_le_mul_of_nonneg_right (by linarith only [he]) o.2.pos.le
  have he := widen ht r.bp r.tiny hs hl hw'
  refine ⟨singleton_subset_iff.mpr hi,empty_subset _,by simp,by simp [pass],Subset.rfl,
    ?_,?_,?_⟩
  · intro j h'
    simp only [union_empty,mem_singleton] at h'
    subst j
    exact ⟨he.1,hm⟩
  · exact fun _ _ => slices_fit s hv hz ht r.close h hj h₁ h₂
  · simp only [pass,bill,union_empty,sum_singleton,card_empty,card_singleton,
      Nat.cast_zero,Nat.cast_one,zero_mul,mul_one,add_zero]
    rw [show mean (depth p) F = _ from mean_value s a p w] at hc
    change (d:ℝ)+lg o.2.len-lg (x.z i).len ≤ a*w (init (s.out p o.1))-a*value w (s.parts (x.f i)) at hc
    linarith only [he.2,hc]

end Divide

end
end Sorting.Pooling.Fold
