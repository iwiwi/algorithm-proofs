module

public import Sorting.Live.Single
public import Sorting.Pooling.Full
public import Sorting.Steady

@[expose] public section

/-!
# Two available constructions and the smaller population requirement
-/

namespace Sorting.Live
open Finset

noncomputable section

open Pooling
variable {H : ℕ} {L B : ℝ}

theorem cheap (hl : params.minLength ≤ L) (hp : 0 < B) (hb : B ≤ cutoff)
    (hm : 1/B^7 ≤ (H:ℝ)) : Single params theta L B H := by
  classical
  intro I inst hi
  obtain ⟨T,hT⟩ := base_exists hl hp (hb.trans cutoff_small)
  have he : params.rate*B = Pair.margin B := by change (1/10000:ℝ)*B=B/10000;ring
  obtain ⟨m,h₀,h₁,h₂⟩ := choose_dyadic hp hb
  have hx : ((2:ℝ)^m)^7000 ≤ H := by
    apply le_trans _ hm
    rw [le_div_iff₀ (pow_pos hp 7),mul_comm]
    have hh := pow_le_pow_left₀ (by positivity) h₁ 7
    rw [mul_pow,←pow_mul,one_pow] at hh
    exact hh
  have hg : Growth B H (2^m) m := ⟨hp,h₀,rfl,h₁,h₂,hx⟩
  obtain ⟨_,_,_,q,hq⟩ := hg.plan hT
  have hg' : Game realAnswer (Interior (I := I) L) (Prepared hT) :=
    q.run (by rw [hi]) hq
  suffices ht : Game realAnswer (Interior (I := I) L) (fun ω (z : I → Ticket) d =>
      ValidRound params theta L B z d ∧ ∀ i, (z i).Covers (ω i)) by
    obtain ⟨t,ht⟩ := ht
    exact ⟨t,fun ω hi hw _ => ht ω ⟨hi,hw⟩⟩
  apply hg'.bind
  intro z d
  let P (ω : I → ℝ) := Interior L ω ∧ Prepared hT ω z d
  by_cases hr : ∃ ω, P ω
  · obtain ⟨ω,_,hw,m,hp,hc⟩ := hr
    have hs := hp.settle (P := P) (fun i _ => (expand hT (hw i).1 (hw i).2).1)
      (fun ω h i _ => (expand hT (h.2.1 i).1 (h.2.1 i).2).2)
    apply hs.mono (fun _ h => h)
    intro ω' _ o n ho
    rw [ValidRound,he]
    refine ⟨⟨fun i => (ho.1 i (mem_univ _)).1,?_⟩,fun i => (ho.1 i (mem_univ _)).2⟩
    have hd := ho.2
    simp only [scaled,Span.dilate_price,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hd
    rw [Nat.cast_add,show params.gain = 1 by rfl,one_mul]
    unfold change at hc
    linarith only [hd,hc]
  · let : Nonempty Ticket := ⟨⟨0,0,none⟩⟩
    exact Game.vacuous hr


theorem steady (hl : Steady.params.minLength ≤ L) (hp : 0 < B) (hb : B ≤ 1)
    (hm : 1/(Steady.params.rate*B)^Steady.params.p ≤ (H:ℝ)) :
    Single Steady.params Flex.theta L B H := by
  intro I inst hi
  exact Steady.round I L B hl hp hb hb (hi.symm ▸ hm)

end
end Sorting.Live
