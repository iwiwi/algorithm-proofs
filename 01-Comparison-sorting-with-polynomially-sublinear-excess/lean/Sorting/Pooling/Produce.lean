module

public import Sorting.Pooling.Dyad

@[expose] public section

/-!
# The direct path inequality and conversion to a round
-/

namespace Sorting.Pooling
open Finset

noncomputable section

variable {L B T b : ℝ} {I : Type} [Fintype I] [DecidableEq I]
  {h : Base L B T} {z : I → Span} {d : ℕ}

def change (B : ℝ) (z : I → Span) (d : ℕ) :=
  (d:ℝ)+(∑ i, (z i).fee B theta)-Fintype.card I*B

def Ready (B : ℝ) (s : Span) := s.Bounded 1 (Pair.margin B) 200
def scaled (h : Base L B T) (z : I → Span) := fun i => (z i).dilate h.lp

def Paid (h : Base L B T) (z : I → Span) (d : ℕ) : Prop :=
  ∃ m, Pair.Pairs (scaled h z) L B theta univ m ∧
    change B z d ≤ m*Pair.reward B - Fintype.card I*Pair.margin B

def Prepared (h : Base L B T) (ω : I → ℝ) (z : I → Span) (d : ℕ) : Prop :=
  (∀ i, Ready B (z i) ∧ (z i).Has (ω i/L)) ∧ Paid h z d

/-- A normalized supply of matched intervals. A path can also pay entirely
by a decrease in the potential and use no pairs. -/
def Producer (b : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] {L B T : ℝ} (h : Base L B T),
    B ≤ b → 1/(Pair.margin B)^200 ≤ (Fintype.card I:ℝ) →
      Game realAnswer (Interior (I := I) L) (Prepared h)

theorem paid_of_low (h : Base L B T) (hc : change B z d ≤ -Fintype.card I*Pair.margin B) :
    Paid h z d := ⟨0,.nil _,by simpa using hc⟩

/-- It suffices to pay an allowance plus a linear penalty for any missing
members of the last population. -/
theorem paid_of_delivery {A : Type} [Fintype A] (h : Base L B T)
    {v : Finset I} {f : I → Bool × A} {q : Bool × A → ℝ}
    (he : ∀ a, ∀ i ∈ v, ∀ j ∈ v, f i = (true,a) → f j = (false,a) →
      Pair.Good (scaled h z i) (scaled h z j) L B theta)
    (hm : 7/1000*Fintype.card I ≤ Pair.overlap q)
    (hc : change B z d + Pair.reward B*loss (q-tally f v) ≤
      (158/100000)*B*Fintype.card I) : Paid h z d := by
  obtain ⟨m,hp,hm'⟩ := Pair.match_exists (subset_univ v) he
  refine ⟨m,hp,?_⟩
  have hu := hm.trans (Pair.lower q (tally f v))
  rw [← hm'] at hu
  unfold Pair.reward Pair.margin at *
  linarith only [hc,mul_le_mul_of_nonneg_left hu h.bp.le]

omit [Fintype I] [DecidableEq I] in
theorem expand {s : Span} {x : ℝ} (h : Base L B T) (hs : Ready B s) (hx : s.Has (x/L)) :
    (s.dilate h.lp).Bounded L (Pair.margin B) 200 ∧ (s.dilate h.lp).Has x := by
  refine ⟨⟨mul_nonneg hs.1 h.lp.le,mul_le_of_le_one_left h.lp.le hs.2.1,?_⟩,
    (le_div_iff₀ h.lp).mp hx.1,(div_le_iff₀ h.lp).mp hx.2⟩
  rw [Span.dilate_len,mul_comm L]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_mul] using hs.2.2) h.lp.le

theorem Producer.round (h : Producer b) (hb : b ≤ 1/1000) : ContinuousRound params theta b := by
  classical
  intro I inst L B hL hB _ hh hsize
  obtain ⟨T,hT⟩ := base_exists hL hB (hh.trans hb)
  have he : params.rate*B = Pair.margin B := by change (1/10000:ℝ)*B=B/10000;ring
  rw [he] at hsize
  have hg := h I hT hh hsize
  suffices ht : Game realAnswer (Interior (I := I) L) (fun ω (z : I → Ticket) d =>
      ValidRound params theta L B z d ∧ ∀ i, (z i).Covers (ω i)) by
    obtain ⟨t,ht⟩ := ht
    exact ⟨t,fun ω hi hw _ => ht ω ⟨hi,hw⟩⟩
  apply hg.bind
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

theorem Producer.target (h : Producer b) (hp : 0 < b) (hb : b ≤ 1/1000) : Target :=
  ⟨b,by decide,hp,hb.trans (by norm_num),by
    simpa only [theta,show ((40000:ℕ):ℝ) = 40000 by norm_num] using h.round hb⟩

end
end Sorting.Pooling
