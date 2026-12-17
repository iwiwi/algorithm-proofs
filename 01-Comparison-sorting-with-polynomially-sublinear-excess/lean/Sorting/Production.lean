module

public import Sorting.Pairs
public import Sorting.Reduction

@[expose] public section

/-!
# Reduction to producing enough free intervals

There is no requirement that the intervals be independent at the output.
The price of erasing previous information is included by using the product
of their lengths. A negative cost on a branch can replace some or all of
the required pairs on that branch.
-/

namespace Sorting
open Finset
noncomputable section

def priceIndex (L : ℝ) := ⌊lg (L/1000)⌋₊
def discount (L b : ℝ) := (1-b) * (2:ℝ)^priceIndex L

theorem price_bounds {L : ℝ} (h : 1000 ≤ L) :
    L/2000 ≤ (2:ℝ)^priceIndex L ∧ (2:ℝ)^priceIndex L ≤ L/1000 := by
  have hp : 0 < L/1000 := by linarith
  have hn := lg_nonneg (show 1 ≤ L/1000 by linarith)
  have hlo : (2:ℝ)^priceIndex L ≤ L/1000 := by
    rw [← lg_le_iff (by positivity) hp,lg_two_pow]
    exact Nat.floor_le hn
  have hhi : L/1000 ≤ (2:ℝ)^(priceIndex L + 1) := by
    rw [← lg_le_iff hp (by positivity),lg_two_pow,Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  rw [pow_succ] at hhi
  exact ⟨by linarith,hlo⟩

theorem discount_bounds {L b : ℝ} (h : 1000 ≤ L) (hb : 0 < b) (hb' : b ≤ 1/1000) :
    L/2100 ≤ discount L b ∧ discount L b ≤ L/1000 := by
  obtain ⟨hl,hu⟩ := price_bounds h
  unfold discount
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hb' (show 0 ≤ (2:ℝ)^priceIndex L by positivity),hl,h]
  · exact (mul_le_of_le_one_left (by positivity) (by linarith : 1-b ≤ 1)).trans hu

structure Admissible (c : Params) (θ : ℝ) : Prop where
  hp : 2^24 ≤ c.p
  hθ : 0 < θ
  tiny : (2:ℝ)^65 * θ ≤ c.rate
  rate : c.rate ≤ 1/1000
  length : 1000 ≤ c.minLength

variable {c : Params} {L B θ : ℝ}

theorem Admissible.control (h : Admissible c θ) (hl : c.minLength ≤ L)
    (hb : 0 < B) (hb' : B ≤ 1) :
    Match.Control L B (c.rate*B) θ (discount L (c.rate*B)) (priceIndex L) c.p := by
  have hp := mul_pos c.rate_pos hb
  have hsmall := (mul_le_of_le_one_right c.rate_pos.le hb').trans h.rate
  have hd := discount_bounds (h.length.trans hl) hp hsmall
  refine ⟨c.length_pos.trans_le hl,?_,?_,h.hθ.le,?_,rfl,?_,h.hp⟩
  · linarith only [mul_le_mul_of_nonneg_right h.rate hb.le,hb]
  · linarith only [h.tiny,h.rate]
  · linarith only [mul_le_mul_of_nonneg_right h.tiny hb.le]
  · linarith only [hd.1,h.length,hl]

/-- A larger dyadic side still meets all the pairing hypotheses. -/
theorem Match.Control.raise {T b : ℝ} {k p : ℕ} (h : Control L B b θ T k p) (q : ℕ) :
    Control L B b θ (T*2^q) (k+q) p := by
  refine ⟨h.lp,h.bB,h.smallθ,h.nnθ,h.penalty,?_,?_,h.power⟩
  · rw [h.dyad,pow_add,mul_assoc]
  · have ht : 0 < T := by linarith only [h.lp,h.size]
    linarith only [h.size,le_mul_of_one_le_right ht.le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := q))]

def Interior {I : Type} (L : ℝ) (ω : I → ℝ) : Prop :=
  Function.Injective ω ∧ ∀ i, 0 < ω i ∧ ω i < L

/-- The remaining production problem. Each path can return any family of
free intervals. A penalty pays for the next round, and a credit is given
for every disjoint aligned pair. -/
def Production (c : Params) (θ : ℝ) (cap : ℝ := 1) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (L B : ℝ),
    c.minLength ≤ L → 0 < B → B ≤ 1 → B ≤ cap → 1/(c.rate * B)^c.p ≤ (Fintype.card I:ℝ) →
    Game realAnswer (Interior (I := I) L) (fun ω (z : I → Span) d =>
      (∀ i, (z i).Bounded L (c.rate*B) c.p ∧ (z i).Has (ω i)) ∧
      ∃ m q : ℕ, Match.Pairs z (discount L (c.rate*B)*2^q) (c.rate*B) univ m ∧
      (d:ℝ) + (∑ i, (z i).price L B θ) - m*(c.rate*B/4) ≤
        (Fintype.card I:ℝ)*(lg L+B-c.gain*(c.rate*B)))

theorem Production.round {cap : ℝ} (h : Production c θ cap) (ha : Admissible c θ) : ContinuousRound c θ cap := by
  classical
  intro I inst L B hL hB hB' hh hsize
  have hg := h I L B hL hB hB' hh hsize
  have hctrl := ha.control hL hB hB'
  suffices ht : Game realAnswer (Interior (I := I) L) (fun ω (z : I → Ticket) d =>
      ValidRound c θ L B z d ∧ ∀ i, (z i).Covers (ω i)) by
    obtain ⟨t,ht⟩ := ht
    exact ⟨t,fun ω hi hw _ => ht ω ⟨hi,hw⟩⟩
  apply hg.bind
  intro z d
  let P (ω : I → ℝ) := Interior L ω ∧
    (∀ i, (z i).Bounded L (c.rate*B) c.p ∧ (z i).Has (ω i)) ∧
    ∃ m q : ℕ, Match.Pairs z (discount L (c.rate*B)*2^q) (c.rate*B) univ m ∧
      (d:ℝ) + (∑ i, (z i).price L B θ) - m*(c.rate*B/4) ≤
        (Fintype.card I:ℝ)*(lg L+B-c.gain*(c.rate*B))
  by_cases hr : ∃ ω, P ω
  · obtain ⟨ω,_,hw,m,q,hm,he⟩ := hr
    have hs := hm.settle (P := P) (hctrl.raise q) hB.le (fun i _ => (hw i).1)
      (fun ω h i _ => (h.2.1 i).2)
    apply hs.mono (fun _ h => h)
    intro ω' _ o n ho
    refine ⟨⟨fun i => (ho.1 i (mem_univ _)).1,?_⟩,fun i => (ho.1 i (mem_univ _)).2⟩
    rw [Nat.cast_add]
    linarith only [ho.2,he]
  · let : Nonempty Ticket := ⟨⟨0,0,none⟩⟩
    exact Game.vacuous hr

/-- The abstract producer must still be constructed to apply this theorem. -/
theorem Production.power (h : Production c θ) (ha : Admissible c θ) : PowerSaving :=
  reduction (h.round ha) ha.hθ

end
end Sorting
