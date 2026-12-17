module

public import Sorting.Pooling.CRedeem

@[expose] public section

/-!
# The root and total cost of a paid tournament
-/

namespace Sorting.Crown
open Tourney (Band size size_pos size_succ pow_rad Cup knockout)
open Finset

noncomputable section

variable {Ω I Q : Type} {f : Ω → Q → Bool} {P : Ω → Prop} {x : Ω → ℝ}
  {g : I → Ω → ℝ} {u : Finset I} {j i n : ℕ} {L r b β E a : ℝ}
  {F : ℕ → ℝ} {A : Band} {pay : Span → ℝ}

def RootBin (A : Band) (L : ℝ) (j : ℕ) (F : ℕ → ℝ) (i : ℕ) : Prop :=
  A.lo^size j = Reward.edge (bins j) F i * L^size j ∧
  A.hi^size j = Reward.edge (bins j) F (i+1) * L^size j

def RootReward (pay : Span → ℝ) (L : ℝ) (j : ℕ) (a : ℝ) : Prop :=
  ∃ (F : ℕ → ℝ) (E : ℝ), Reward (bins j) F E ∧ a ≤ mean (bins j) F ∧
    ∀ i < bins j, ∀ A : Band, RootBin A L j F i → Redeem pay j A (F i)

def gross (L β r b : ℝ) (j : ℕ) :=
  (size j:ℝ)*(lg L + 300*β + 12*b + 115/2*r)

theorem over_exact (b r : ℝ) (j : ℕ) : over b r (j+1) = (size (j+1):ℝ)*(12*b+115/2*r) -
    12*b - (91+4*((j:ℝ)+1))*r := by
  induction j with
  | zero => norm_num [over,extra,bits,size];ring
  | succ j ih =>
    rw [over,ih,extra,bits,size_succ (j+1)]
    push_cast
    ring

theorem over_le (hs : Small L r b β) (j : ℕ) :
    over b r j + r*(bits j:ℝ) ≤ (size j:ℝ)*(12*b+115/2*r) := by
  cases j with
  | zero => norm_num [over,bits,size];linarith only [hs.bp,hs.rp]
  | succ j =>
    rw [over_exact,bits]
    push_cast
    linarith only [hs.bp,hs.rp]

theorem root_bound (hr : Reward (bins j) F E) (hi : i < bins j)
    (hA : RootBin A L j F i) (hs : Small L r b β) :
    A.hi ≤ L ∧
    (1+r)*(((size j:ℝ)-1) + bits j) + treeBudget j A L r β b (F i) ≤ gross L β r b j - mean (bins j) F := by
  have hL := hs.lp
  have hp := pow_pos hL (size j)
  have hv : A.vol j = Reward.mass (bins j) F i * L^size j := by
    rw [Band.vol,hA.2,hA.1,Reward.mass,sub_mul]
  have hu : A.hi ≤ L := by
    apply (pow_le_pow_iff_left₀ A.hp.le hL.le (size_pos j).ne').mp
    rw [hA.2]
    exact mul_le_of_le_one_left hp.le (hr.edge_bounds hi).2
  have he : L^size j ≤ inflation j 0 * A.vol j := by
    have hb := (div_le_iff₀ (mul_pos (by norm_num) hr.cast_pos)).mp (hr.mass_bounds hi).1
    rw [hv,inflation,pow_zero]
    linarith only [mul_le_mul_of_nonneg_right hb hp.le,hp]
  have hprice := mul_le_mul_of_nonneg_left (initial hs.lp hu he) hs.wp
  have hc := bin_cost hr hi hp hv
  rw [lg_pow] at hc
  refine ⟨hu,?_⟩
  unfold treeBudget price gross
  linarith only [hprice,hc,over_le hs j]

theorem root_game (cx : Cuts f P x) (hx : ∀ ω, P ω → 0 ≤ x ω ∧ x ω ≤ L)
    (hr : Reward (bins j) F E) (hL : 0 < L) :
    Game f P (fun ω (out : ℕ × Band) d =>
      out.1 < bins j ∧ d = bits j ∧ out.2.Has (x ω) ∧ RootBin out.2 L j F out.1) := by
  let edge (i : ℕ) := Reward.edge (bins j) F i * L^size j
  have he (i) (hi : i < bins j) : edge i < edge (i+1) :=
    mul_lt_mul_of_pos_right (hr.strict hi) (pow_pos hL _)
  have hp (i) (hi : i < bins j) : 0 ≤ edge i :=
    mul_nonneg (hr.edge_bounds hi.le).1 (pow_pos hL _).le
  let cap (i : ℕ) : Band := if hi : i < bins j then
    (Band.mk ⟨edge i,edge (i+1),he i hi⟩ (hp i hi)).unpower j else
      ⟨⟨0,1,zero_lt_one⟩,le_rfl⟩
  have hstart : edge 0 = 0 := by simp [edge]
  have hstop : edge (2^bits j) = L^size j := by
    change Reward.edge (bins j) F (bins j) * _ = _
    rw [Reward.edge_last hr.count,one_mul]
  have hb (ω) (h : P ω) : edge 0 ≤ x ω ^ size j ∧ x ω ^ size j ≤ edge (2^bits j) := by
    rw [hstart,hstop]
    exact ⟨pow_nonneg (hx ω h).1 _,pow_le_pow_left₀ (hx ω h).1 (hx ω h).2 _⟩
  apply ((cx.power (fun ω h => (hx ω h).1) j).locate (bits j) edge hb).ret
    (fun i _ => (i,cap i))
  intro ω h i d ho
  obtain ⟨hi,hl,hu,hd⟩ := ho
  change i < bins j at hi
  dsimp only [cap]
  rw [dite_eq_left hi]
  exact ⟨hi,hd,Band.unpower_has _ j (hx ω h).1 ⟨hl,hu⟩,
    pow_rad j (hp i hi),pow_rad j ((hp i hi).trans (he i hi).le)⟩

variable [DecidableEq I]

/-- Price a full group using only a finite recursive reward certificate. -/
theorem tournament (c : Oracle f P g) (hc : u.card = size j)
    (hw : ∀ ω, P ω → ∀ i ∈ u, 0 ≤ g i ω ∧ g i ω ≤ L) (hs : Small L r b β)
    (h : RootReward pay L j a) :
    Earn f P g u pay L β r L (gross L β r b j - a) := by
  obtain ⟨F,E,hr,hmean,hbonus⟩ := h
  apply (knockout c hc).bind
  rintro ⟨i,R⟩ d
  let P₁ (ω : Ω) := P ω ∧ R ω ∧ Cup g R j u i ∧ d+1 = size j
  by_cases h₁ : ∃ ω, P₁ ω
  · obtain ⟨_,_,_,hcup,hd⟩ := h₁
    have hx (ω : Ω) (hω : P₁ ω) := hw ω hω.1 i hcup.member
    apply (root_game ((c.cut i).restrict (P' := P₁) (fun _ h => h.1)) hx hr hs.lp).bind
    rintro ⟨k,B⟩ e
    let P₂ (ω : Ω) := P₁ ω ∧ k < bins j ∧ e = bits j ∧ B.Has (g i ω) ∧ RootBin B L j F k
    by_cases h₂ : ∃ ω, P₂ ω
    · obtain ⟨_,_,hk,he,_,hB⟩ := h₂
      have ht := redeem_aux (P := P₂) hcup (fun _ h => h.1.2.1)
        (hbonus k hk B hB) hs (c.restrict fun _ h => h.1.1)
        (fun ω h i hi => (hw ω h.1.1 i hi).1) (fun _ h => h.2.2.2.1)
      obtain ⟨hu,hcost⟩ := root_bound hr hk hB hs
      apply Game.mono (ht.mono (fun _ h => h) hu le_rfl) (fun _ h => h)
      intro ω _ z n hz
      refine ⟨hz.1,?_⟩
      rw [he,Nat.cast_add,Nat.cast_add]
      have hd' : (d:ℝ)+1 = size j := by exact_mod_cast hd
      linarith only [hz.2,hcost,hd',congrArg (fun t : ℝ => r*t) hd',hmean]
    · exact Game.done (fun _ => B.val) (fun ω h => (h₂ ⟨ω,h⟩).elim)
  · exact Game.done (fun _ => ⟨0,L,hs.lp⟩) (fun ω h => (h₁ ⟨ω,h⟩).elim)

end
end Sorting.Crown
