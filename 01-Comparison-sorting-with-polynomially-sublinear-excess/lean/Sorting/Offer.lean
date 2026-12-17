module

public import Sorting.Drift

@[expose] public section

/-!
# From nominal value to rewards that can be earned by comparisons
-/

namespace Sorting.Tourney
noncomputable section

/-- A target `F` is supported by a reward if every endpoint in the
allowed displacement earns at least the prescribed scaled target. -/
structure Supports (J : ℕ) (pay : Span → ℝ) (L b : ℝ) (F : ℝ → ℝ) : Prop where
  nn : ∀ z, 0 ≤ pay z
  hit : ∀ x, In01 x → ∀ z : Span, z.lo = 0 →
    |2*z.hi - L*x| ≤ 4*b*L*((J:ℝ)+1) → b * F x ≤ pay z

structure Track (A : Band) (L b : ℝ) (J j r i : ℕ) (x : ℝ) : Prop where
  rank : Good r i
  unit : In01 x
  level : j ≤ r
  height : j ≤ J
  band : ∃ (G : ℕ → ℝ) (E Y : ℝ), Reward (bins r) G E ∧ E ≤ 2*b*size r ∧
    0 < Y ∧ Y ≤ L ∧ |Y - L*x| ≤ 4*b*L*((J:ℝ)-j) ∧ RootBin A Y r G i

variable {J r j i k : ℕ} {A B D : Band} {L b x E : ℝ} {F : ℝ → ℝ}
  {G : ℕ → ℝ} {pay : Span → ℝ}

theorem Track.down (h : Track A L b J (j+1) r i x) (hp : 0 < b) :
    Track A L b J j r i x := by
  obtain ⟨G,E,Y,hg,he,hy,hu,hd,hb⟩ := h.band
  have ht := hy.trans_le hu
  refine ⟨h.rank,h.unit,(Nat.le_succ _).trans h.level,(Nat.le_succ _).trans h.height,
    G,E,Y,hg,he,hy,hu,hd.trans ?_,hb⟩
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [mul_pos hp ht]

theorem Track.split (h : Track A L b J (j+1) r i x) (hp : 0 < b) (hs : 4*b ≤ 1)
    (hg : Reward (bins j) G E) (he : E ≤ 2*b*size j) (hj : 0 < j) (hk : Good j k)
    (hh : Regular A j G k → Precise A B D j G k) :
    B = A ∧ Track D L b J j j k (x * inc r i j) := by
  obtain ⟨R,e,Y,hr,hu,hy,hl,hd,hb⟩ := h.band
  obtain ⟨h₁,h₂,h₃⟩ := hh (hb.reg_good hy.le h.rank hr
    ((Nat.le_succ _).trans h.level) hj hk hg)
  obtain ⟨h₄,h₅⟩ := hb.advance hy h.rank hr hu hp hs hl hd j
  refine ⟨h₁,hk,h.unit.mul ((inc_mem r i j).unit h.rank.lt),le_rfl,
    (Nat.le_succ _).trans h.height,G,E,pivot A j,hg,he,pivot_pos _ _,h₄,h₅.trans ?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one];exact le_of_eq (by ring)
  · rw [RootBin,pivot_power];exact ⟨h₂,h₃⟩

theorem Track.last (h : Track A L b J 1 r i x) (hp : 0 < b) (hs : 4*b ≤ 1)
    (hg : Reward (bins 0) G E) (he : E ≤ 2*b)
    (hh : Regular A 0 G 0 → Precise A B D 0 G 0) (hc : Supports J pay L b F) :
    b*F (x*inc r i 0) ≤ pay D.val := by
  obtain ⟨R,e,Y,hr,hu,hy,hl,hd,hb⟩ := h.band
  obtain ⟨_,h₂,h₃⟩ := hh (hb.reg_zero hy.le h.rank hr h.level hg)
  obtain ⟨h₄,h₅⟩ := hb.advance hy h.rank hr hu hp hs hl hd 0
  have ht := pivot_pos A 0
  have hm := hg.deviation (show 1 ≤ bins 0 from bins_pos _)
  have h₆ : bins 0 = 2 := rfl
  have h₇ : size 0 = 1 := rfl
  rw [h₆,Nat.cast_one,Nat.cast_ofNat] at hm
  rw [← pivot_power,h₆,h₇,pow_one,pow_one] at h₃
  apply hc.hit _ (h.unit.mul ((inc_mem _ _ _).unit h.rank.lt))
  · rw [h₇,pow_one,Reward.edge_zero,zero_mul] at h₂
    exact h₂
  · have hq : |2*D.hi - pivot A 0| ≤ 2*b*L := by
      rw [h₃,show 2 * (Reward.edge 2 G 1 * pivot A 0) - pivot A 0 =
        2 * (Reward.edge 2 G 1 - 1/2) * pivot A 0 by ring,
        abs_mul,abs_mul,abs_of_pos ht,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply le_trans _ (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 2*b))
      exact mul_le_mul_of_nonneg_right (by linarith only [hm,he]) ht.le
    rw [Nat.cast_one] at h₅
    change |2*D.hi - _| ≤ _
    rw [← sub_add_sub_cancel (2*D.hi) (pivot A 0)]
    apply (abs_add_le _ _).trans
    linarith only [h₅,hq,mul_pos hp (hy.trans_le hl)]

theorem priced_mean (r : ℕ) (H : ℕ → ℝ) (c : ℝ) :
    mean (bins r) (fun k => if Good r k then c*H k else 0) = c*goodMean r H := by
  rw [← goodMean.mul]
  rfl

theorem priced_valid {H : ℕ → ℝ} (hh : ∀ k, Good r k → In01 (H k))
    (hp : 0 ≤ E) (he : E ≤ 1/2) :
    Reward (bins r) (fun k => if Good r k then E*H k else 0) E := by
  refine ⟨bins_pos _,he,?_⟩
  intro k _
  split
  next hk => exact ⟨mul_nonneg hp (hh k hk).1,mul_le_of_le_one_right hp (hh k hk).2⟩
  next => exact ⟨le_rfl,hp⟩

theorem redeem_base (h : Track A L b J 1 r i x) (hp : 0 < b) (hs : 4*b ≤ 1)
    (hc : Supports J pay L b F) {T : ℝ} (hf : TestFn F T) :
    Redeem pay 1 A (b*size 1*carry 1 r i x F) := by
  rw [carry]
  split
  next =>
    let a := b*F (x * inc r i 0)
    let G (k : ℕ) := if k = 0 then a else 0
    have hu := hf.unit _ (h.unit.mul ((inc_mem r i 0).unit h.rank.lt))
    have ha : 0 ≤ a := mul_nonneg hp.le hu.1
    have ha' : a ≤ b := mul_le_of_le_one_right hp.le hu.2
    have hg : Reward (bins 0) G b := by
      refine ⟨bins_pos _,by linarith only [hs],?_⟩
      intro k _
      unfold G
      split
      · exact ⟨ha,ha'⟩
      · exact ⟨le_rfl,hp.le⟩
    rw [Redeem]
    refine ⟨G,b,hg,?_,?_⟩
    · change b*(↑(2:ℕ):ℝ)*(F _/4) ≤ mean 2 G
      simp only [mean,Finset.sum_range_succ,Finset.sum_range_zero,G,ite_true,
        zero_add,show (1:ℕ) ≠ 0 from by decide,ite_false,add_zero,a,Nat.cast_ofNat]
      exact le_of_eq (by ring)
    · intro k hk B D hh
      by_cases h0 : k = 0
      · subst k
        exact ⟨0,a,redeem_zero hc.nn _ _,h.last hp hs hg (by linarith only [hp]) hh hc,
          by simp [G]⟩
      · exact ⟨0,0,redeem_zero hc.nn _ _,redeem_zero hc.nn _ _,by simp [G,h0]⟩
  next =>
    rw [mul_zero]
    exact redeem_zero hc.nn _ _

end
end Sorting.Tourney
