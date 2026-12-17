module

public import Sorting.Pooling.Charges

@[expose] public section

/-!
# One adaptive tree from the end of the reserve search through the last pivot pass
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

variable [Fintype I] [DecidableEq I] {v : Finset I}

theorem one (hm : (Fintype.card I:ℝ) = M) (c : Oracle f P g) {u : Finset I} {z : I → Span}
    (hu : (u.card:ℝ)+q.N = M) (hr : ∀ i ∈ u, Raw () (z i))
    (hx : ∀ ω, P ω → q.Holds v ω g (raw u z))
    (hc : (d:ℝ)+total B z ≤ B*M+34/10^6*(B*M)) :
    Game f P (fun ω y e => q.First v g ω y (d+e)) := by
  have ht : (u.card:ℝ) ≤ M := (Nat.cast_le.mpr (card_le_univ _)).trans_eq hm
  have hp (ω) (h : P ω) : Proper B g ω z := (hx ω h).1
  have hf := draw_fits q.outer q.mp.le q.sp ht hr
  have hs := draw_rules q.outer q.mp.le q.sp c (Pt.origin q.s.hp) hr hp
  apply (Process.run hf hs (Pt.origin q.s.hp) hp).mono (fun _ h => h)
  exact fun _ h _ _ he => q.first_gain hm hu (hx _ h) hc he

theorem two (hm : (Fintype.card I:ℝ) = M) (c : Oracle f P g)
    (h : Game f P (fun ω y e => q.First v g ω y (d+e))) :
    Game f P (fun ω y e => q.Second v g ω y (d+e)) := by
  apply h.bind
  intro y e
  by_cases ht : ∃ ω, P ω ∧ q.First v g ω y (d+e)
  · obtain ⟨ω,_,⟨hp,he,_,_⟩,hh,hc,_⟩ := ht
    have hf : q.inner.pass.Fits y := ⟨by rw [he];exact disjoint_empty_right _,hh,hc⟩
    have hz : ∀ ω, P ω ∧ q.First v g ω y (d+e) → Proper B g ω y.z := fun _ h => h.2.1.1
    have ho := q.inner.rules hf (c.restrict (fun _ h => h.1)) hz (fun i => (hp i).1) q.start
    apply (Process.run hf ho q.start hz).mono (fun _ h => h)
    exact fun _ h _ _ hy => by rw [←Nat.add_assoc];exact q.second_gain hm h.2 hy
  exact Game.done ⟨y.z,∅,fun _ => q.start,∅⟩ (fun ω h => (ht ⟨ω,h⟩).elim)

theorem three (hm : (Fintype.card I:ℝ) = M) (c : Oracle f P g)
    (h : Game f P (fun ω y e => q.Second v g ω y (d+e))) :
    Game f P (fun ω y e => q.Stage v.card 0 g ω y (d+e)) := by
  apply h.bind
  intro y e
  by_cases ht : ∃ ω, P ω ∧ q.Second v g ω y (d+e)
  · obtain ⟨ω,_,⟨_,he,_,_⟩,hh,hc,_⟩ := ht
    have hf : (q.parts.pass q.s q.r.ρ).Fits y := ⟨by rw [he];exact disjoint_empty_right _,hh,hc⟩
    have hz : ∀ ω, P ω ∧ q.Second v g ω y (d+e) → Proper B g ω y.z := fun _ h => h.2.1.1
    have ho := Divide.rules hf (c.restrict (fun _ h => h.1)) hz
    apply (Process.run hf ho (q.tag 0) hz).ret (fun x _ => assemble x v)
    exact fun _ h _ _ hy => by rw [←Nat.add_assoc];exact q.third_gain hm h.2 hy
  exact Game.done ⟨y.z,∅,fun _ => q.tag _,∅⟩ (fun ω h => (ht ⟨ω,h⟩).elim)

theorem final_stage (hm : (Fintype.card I:ℝ) = M) (c : Oracle f P g)
    {u : Finset I} {z : I → Span} (hu : (u.card:ℝ)+q.N = M)
    (hr : ∀ i ∈ u, Raw () (z i)) (hx : ∀ ω, P ω → q.Holds v ω g (raw u z))
    (hc : (d:ℝ)+total B z ≤ B*M+34/10^6*(B*M)) :
    Game f P (fun ω y e => q.Stage v.card 6 g ω y (d+e)) :=
  q.execute le_rfl hm c (q.three hm c (q.two hm c (q.one hm c hu hr hx hc)))

end Program

end
end Sorting.Pooling
