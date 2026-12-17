module

public import Sorting.Live.Terms

@[expose] public section

/-!
# Completing, rounding, or bisecting a returned ticket
-/

namespace Sorting.Live.Board
open Finset

noncomputable section

variable {q : Board} {n : ℕ} {P Q : Promise n} {r u v g : Finset (Fin n)}
  {f : q.Map n} {j : q.Level} {a e : ℝ} {x y : Fin n}

theorem threshold (h : Known P r) (hx : x ∉ r) (a : ℝ) :
    Game answer P (fun ρ (b : Bool) d => d ≤ 1 ∧ b = decide ((gap r x ρ:ℝ) < a)) := by
  obtain ⟨z,hz⟩ := compile_cut h hx a
  cases z with
  | inl b => exact Game.done b (fun ρ hρ => ⟨by decide,hz ρ hρ⟩)
  | inr p =>
    apply Game.ask p
    · apply Game.done true
      exact fun ρ hρ => ⟨le_rfl,hρ.2.symm.trans (hz ρ hρ.1)⟩
    · apply Game.done false
      exact fun ρ hρ => ⟨le_rfl,hρ.2.symm.trans (hz ρ hρ.1)⟩

theorem mark {k p : ℕ} {d : ℝ} (ha : 0 ≤ a)
    (hs : d + q.H + 1 ≤ (2:ℝ)^k) (h : a ≤ (p:ℝ) ∧ (p:ℝ) < a+d) :
    Good j p (.ready k,⌊a⌋₊) := by
  have hh : (p:ℝ) + q.H ≤ ⌊a⌋₊ + (2:ℝ)^k := by
    linarith only [Nat.lt_floor_add_one a,h.2,hs]
  exact ⟨Nat.cast_le.mp ((Nat.floor_le ha).trans h.1),by exact_mod_cast hh⟩

namespace Terms
variable (s : Terms q j) {d : ℝ} {z : Ticket}

theorem fresh (ha : 0 ≤ a) (hp : 0 < d) (hs : d ≤ q.L j/2)
    (ht : q.t*(q.H+1:ℝ) ≤ d) :
    ∃ y : q.Result, q.fee y.1 ≤ s.bill d + 4/q.t ∧
      ∀ p : ℕ, a ≤ (p:ℝ) ∧ (p:ℝ) < a+d → Good j p y := by
  rcases s.cover _ hp hs with h|⟨i,hi,hd,h⟩
  · refine ⟨(.ready (finishCost d q.H),⌊a⌋₊),?_,
      fun _ h => mark ha (lg_ceil_pow (by positivity)) h⟩
    change (finishCost d q.H:ℝ) ≤ _
    unfold bill
    linarith only [h,finishCost_le hp q.pos ht le_rfl]
  refine ⟨(.wait i a 0,0),?_,fun p h =>
    ⟨hi,ha,rfl,h.1,h.2.trans_le (add_le_add_right hd _)⟩⟩
  change q.price i + q.extra i 0 ≤ _
  rw [extra,mul_zero,min_eq_right q.pos.le,add_zero]
  unfold bill
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) q.pos.le))

theorem marked {k : ℕ} (hz : z.Valid (q.L j) (s.c.rate*s.B) s.c.p)
    (hk : z.mark = some k) : z.len + q.H + 1 ≤ (2:ℝ)^k := by
  have hp := s.bp
  have hc := s.c.rate_pos
  have ha := s.pad.trans hz.2.2.1
  have he := hz.2.2.2 k hk
  have hl : z.len ≤ (2:ℝ)^k := by
    rw [he]
    exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
  have hh := mul_le_mul_of_nonneg_right s.margin (by positivity : (0:ℝ) ≤ 2^k)
  rw [one_div,←div_eq_inv_mul,div_le_iff₀ q.pos] at hh
  have h : (q.H:ℝ)+1 ≤ s.c.rate*s.B*2^k := by
    apply (mul_le_mul_iff_of_pos_right q.pos).mp
    linarith only [ha,hl,hh,pow_pos (by norm_num : (0:ℝ)<2) k]
  linarith only [he,h]
end Terms


namespace Terms
variable (s : Terms q j) {z : Ticket}

theorem split_ticket (hr : Known P r) (hx : x ∉ r) (ha : 0 ≤ a)
    (hz : z.Valid (q.L j) (s.c.rate*s.B) s.c.p)
    (hw : ∀ ρ, P ρ → a ≤ (gap r x ρ:ℝ) ∧ (gap r x ρ:ℝ) < a+z.len) :
    Game answer P (fun ρ (w : q.Result) d =>
      Good j (gap r x ρ) w ∧ (d:ℝ)+q.fee w.1 ≤ z.charge (q.L j) s.B s.θ + s.overhead) := by
  cases hk : z.mark with
  | some k =>
    refine Game.done (.ready k,⌊a⌋₊) (fun ρ hρ =>
      ⟨mark ha (s.marked hz hk) (hw ρ hρ),?_⟩)
    simpa only [Nat.cast_zero,zero_add,fee,Ticket.charge,hk] using
      (le_add_of_nonneg_right s.nonneg : (k:ℝ) ≤ _)
  | none =>
    have hl := s.pad.trans hz.2.2.1
    have hp : 0 < z.len :=
      lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) q.pos) (by positivity)) hl
    have he : z.charge (q.L j) s.B s.θ = s.bill z.len := by simp [Ticket.charge,hk,bill]
    rw [he]
    rcases le_or_gt z.len (q.L j/2) with hv|hv
    · obtain ⟨w,hw₁,hw₂⟩ := s.fresh ha hp hv (by linarith only [hl,hp])
      exact Game.done w (fun ρ hρ =>
        ⟨hw₂ _ (hw ρ hρ),by
          rw [Nat.cast_zero,zero_add]
          exact hw₁.trans (add_le_add le_rfl s.over)⟩)
    have hu : z.len ≤ q.L j := by linarith only [hz.1,hz.2.1]
    have hhalf : z.len/2 ≤ q.L j/2 := by linarith only [hu]
    have ht : q.t*(q.H+1:ℝ) ≤ z.len/2 := by linarith only [hl]
    obtain ⟨l,cl,vl⟩ := s.fresh ha (half_pos hp) hhalf ht
    obtain ⟨u,cu,vu⟩ := s.fresh (add_nonneg ha (half_pos hp).le) (half_pos hp) hhalf ht
    apply (threshold hr hx (a+z.len/2)).ret (fun b _ => if b then l else u)
    intro ρ hρ b d hb
    have hc : (d:ℝ) ≤ 1 := by exact_mod_cast hb.1
    have hh := s.fall hp hu hv
    have h' := hw ρ hρ
    cases b with
    | false =>
      have hg : a+z.len/2 ≤ (gap r x ρ:ℝ) :=
        le_of_not_gt (of_decide_eq_false hb.2.symm)
      refine ⟨vu _ ⟨hg,by linarith only [h'.2]⟩,?_⟩
      change (d:ℝ)+q.fee u.1 ≤ _
      unfold overhead
      linarith only [cu,hc,hh]
    | true =>
      exact ⟨vl _ ⟨h'.1,of_decide_eq_true hb.2.symm⟩,by
        change (d:ℝ)+q.fee l.1 ≤ _
        unfold overhead
        linarith only [cl,hc,hh]⟩

end Terms


end
end Sorting.Live.Board
