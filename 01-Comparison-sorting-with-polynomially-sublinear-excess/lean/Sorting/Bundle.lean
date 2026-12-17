module

public import Sorting.Make

@[expose] public section

/-!
# Selecting dense families of matched groups
-/

namespace Sorting.Stock
noncomputable section
open Finset Jitter

structure Bundle {I : Type} [Fintype I] (c : Spec) (τ : I → Tag) (y : I → Span)
    (a dir : Bool) (x : Key) (z : ℝ) (v : Finset I) : Prop where
  sub : v ⊆ bin τ (before a dir x)
  size : v.card = c.m
  near : |z-c.h.W a dir x| ≤ 13*c.h.w
  tight : ∀ i ∈ v, |z-aim (c.ν dir) dir (y i)| ≤ c.η

variable {I Ω Q : Type} [Fintype I] {c : Spec} {τ : I → Tag} {y : I → Span}
  {F : Ω → Q → Bool} {P : Ω → Prop} {X : I → Ω → ℝ}
  {a dir : Bool} {x : Key} {z : ℝ} {v : Finset I} {u t : Finset Key}
  {s : Span} {d : ℕ} {p : Key → ℝ} {U : ℝ}

theorem Stable.source (h : Stable c τ y) {i : I} (hi : i ∈ bin τ (before a dir x)) :
    x ∈ c.h.keys ∧ c.h.source a dir x (y i) :=
  (c.correct_before _ _ _ _).mp (h.in_bin hi)

namespace Engine
variable (h : Engine c τ y F P X)
include h

theorem bundle (hr : loaded c τ (before a dir x)) :
    ∃ z v, Bundle c τ y a dir x z v := by
  let f := fun i => aim (c.ν dir) dir (y i)
  have hb : c.ν dir ≤ c.h.b/1000 := by linarith only [c.small_bias dir,c.q_max dir,c.h.bp]
  have hh (i) (hi : i ∈ bin τ (before a dir x)) : 0 ≤ f i ∧ f i < 1 := by
    obtain ⟨hx,hy⟩ := h.state.source hi
    have he := Layout.aim_location h.rules.staged hy hx (h.state.unit _) (c.νp dir) hb
    dsimp only [f]
    constructor <;> linarith only [he.1,he.2]
  obtain ⟨w,hw,hm,hc⟩ := grouping h.rules.initial hr h.rules.gm f hh
  obtain ⟨i,hi⟩ := card_pos.mp (hm.symm ▸ h.rules.mp : 0 < w.card)
  obtain ⟨hx,hy⟩ := h.state.source (hw hi)
  exact ⟨f i,w,hw,hm,Layout.aim_near h.rules.staged hy hx (h.state.unit _) (c.νp dir) hb,hc i hi⟩

theorem choose_bundles (hu : c.h.Active u) (hw : ∀ x ∈ u, loaded c τ (before a dir x)) :
    ∃ (p : Key → ℝ) (v : Key → Finset I) (t : Finset Key),
      t ⊆ c.h.batch u a dir ∧
      Lines.Dense c.h.R c.g t (fun x => (c.h.R:ℝ)*p x) ∧
      ∀ x ∈ t, Bundle c τ y a dir x (p x) (v x) := by
  classical
  have he (x : Key) : ∃ z v, x ∈ c.h.batch u a dir → Bundle c τ y a dir x z v := by
    by_cases hx : x ∈ c.h.batch u a dir
    · obtain ⟨z,v,hv⟩ := h.bundle (hw x (Layout.in_batch hx))
      exact ⟨z,v,fun _ => hv⟩
    · exact ⟨0,∅,fun h' => (hx h').elim⟩
  choose p v hv using he
  obtain ⟨t,ht,hd⟩ := Layout.scaled_targets hu a dir h.rules.big h.rules.long
    (fun x hx => (hv x hx).near)
  exact ⟨p,v,t,ht,hd,fun x hx => hv x (ht hx)⟩

theorem ready (hu : c.h.Active u) (hx : x ∈ c.h.batch u a dir)
    (hb : Bundle c τ y a dir x (p x) v)
    (hc : Coarse c.h.R c.g c.h.b U t (fun j => (c.h.R:ℝ)*p j) s d)
    (hn : |(c.h.R:ℝ)*p x-c.h.R*s.mid| ≤ 8/c.g) :
    Ready s (c.ν dir) dir v y ∧
      2*c.ν dir ≤ c.q dir*mean c.K (wanted s c.K (c.h.wants u a dir x)) := by
  have hr : 0 < (c.h.R:ℝ) := Nat.cast_pos.mpr c.h.rp
  have hh : |s.mid-p x| ≤ 8/c.g/c.h.R := by
    rw [abs_sub_comm,le_div_iff₀ hr,mul_comm,← abs_of_pos hr,← abs_mul,mul_sub]
    exact hn
  have hz := h.rules.close dir
  refine ⟨⟨fun i _ => h.state.unit i,?_⟩,?_⟩
  · intro i hi
    obtain ⟨hk,hk'⟩ := h.state.source (hb.sub hi)
    exact (h.rules.star dir).cross hc (Layout.source_geometry h.rules.staged hk' hk).1 (h.state.unit i)
      ((abs_sub_le _ (p x) _).trans (by linarith only [hh,hb.tight i hi,hz]))
  · have hv : |s.mid-c.h.W a dir x| ≤ 14*c.h.w := by
      apply (abs_sub_le _ (p x) _).trans
      have hp : 0 ≤ c.η := by unfold Spec.η;positivity
      linarith only [hb.near,hh,hz,hp,h.rules.fine dir,c.h.ew]
    exact Layout.useful hu hx hc.low hc.high hv (h.rules.star dir).kp
      h.rules.gran ((c.νp dir).le.trans (c.νq dir)) (c.small_bias dir)

end Engine
end
end Sorting.Stock
