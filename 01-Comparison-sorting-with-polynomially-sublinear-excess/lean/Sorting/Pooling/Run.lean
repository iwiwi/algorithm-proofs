module

public import Sorting.Pooling.Initial

@[expose] public section

/-!
# Executing an entire normalized round from explicit parameter inequalities
-/

namespace Sorting.Pooling
open Finset

noncomputable section


open scoped Classical
open Fold

variable {L B T M h σ δ C : ℝ}

def Constructible (L B T M : ℝ) : Prop :=
  ∃ (h σ δ : ℝ) (q : Program (64*T) B M h σ), Pairing L B T h δ q.r.ρ

namespace Program
variable (q : Program (64*T) B M h σ) {I : Type} [Fintype I] [DecidableEq I]
  {ω : I → ℝ} {d : ℕ}

def coord (L : ℝ) (i : I) (ω : I → ℝ) := ω i/L

theorem deliver (hm : (Fintype.card I:ℝ) = M) (t : Pairing L B T h δ q.r.ρ)
    {x : Lot I (Label h 6)} (hy : q.Stage C 6 (coord L) ω x d) :
    Prepared t.src ω x.z d := by
  obtain ⟨hp,_,_,hh,_,hc⟩ := hy
  refine ⟨hp,t.paid hh ?_⟩
  simp only [change,hm]
  unfold credit total Gear.Rig.price Lot.counts at hc
  norm_num only [Nat.cast_ofNat] at hc
  linarith only [hc,q.pay]

theorem run (hm : (Fintype.card I:ℝ) = M) (t : Pairing L B T h δ q.r.ρ) :
    Game realAnswer (Interior (I := I) L) (Prepared t.src) := by
  have hn : q.N ≤ (univ : Finset I).card :=
    Nat.cast_le (α := ℝ) |>.mp (by rw [card_univ,hm];exact q.size)
  obtain ⟨v,_,hv⟩ := exists_subset_card_eq hn
  have ho : Oracle realAnswer (Interior L) (coord (I := I) L) :=
    (Oracle.real _).divide t.src.lp
  apply (q.prepare hm hv ho (fun _ hw => q.proper hw)).bind
  intro x d
  let P (ω : I → ℝ) := Interior L ω ∧ q.Supply v (coord L) ω x d
  by_cases he : ∃ ω, P ω
  · obtain ⟨ω,_,_,hu,hr,hs⟩ := he
    rcases hs with hs|⟨hc,hs⟩
    · exact Game.done x.z (fun _ h => by
        rw [add_zero];exact ⟨h.2.1,paid_of_low t.src hs⟩)
    let u := univ \ v
    have ht : (u.card:ℝ)+q.N = M := by
      rw [←hv,←Nat.cast_add,card_sdiff_add_card_eq_card (subset_univ v),card_univ,hm]
    have hh (ω) (hw : P ω) : q.Holds x.u ω (coord L) (raw u x.z) :=
      ⟨hw.2.1,rfl,disjoint_of_subset_right hu sdiff_disjoint,hs⟩
    have hg := q.final_stage hm (ho.restrict (P' := P) (fun _ h => h.1)) ht
      (fun i hi => hr i (mem_sdiff.mp hi).2) hh hc
    apply hg.ret (fun y _ => y.z)
    exact fun _ _ _ _ hy => q.deliver hm t hy
  exact Game.done x.z fun ω h => (he ⟨ω,h⟩).elim

end Program

theorem producer_of_constructible {b : ℝ}
    (h : ∀ {L B T M : ℝ}, Base L B T → B ≤ b →
      1/(Pair.margin B)^200 ≤ M → Constructible L B T M) :
    Producer b := by
  intro I _ _ L B T h₀ h₁ h₂
  obtain ⟨_,_,_,q,t⟩ := h h₀ h₁ h₂
  exact q.run rfl t

end
end Sorting.Pooling
