module

public import Sorting.Pooling.Frame

@[expose] public section

/-!
# Discrete batch state

The same function records pending cells and deferred searches. All searches
are deferred until no cell has enough items for another round.
-/

namespace Sorting.Pooling.Frame
open Finset
noncomputable section

variable (s : Frame) {n : ℕ}

abbrev Status := Tray s.G s.J ⊕ ℕ

def charge (L : ℝ) := lg L + s.value L

def fee : s.Status → ℝ
  | .inl v => s.charge (v.len s.w s.X)
  | .inr k => k

def Cert (P : Promise n) (r : Finset (Fin n)) (x : Fin n) : s.Status → Prop
  | .inl v => s.cut < v.len s.w s.X ∧ ∀ ρ, P ρ →
      v.lo s.w ≤ (gap r x ρ:ℝ) ∧ (gap r x ρ:ℝ) < v.lo s.w + v.len s.w s.X
  | .inr k => Window P r x k s.m

def stop : s.Status → ℕ
  | .inl v => finishCost (v.len s.w s.X) s.m
  | .inr k => k

def Φ (u : Finset (Fin n)) (f : Fin n → s.Status) : ℝ := ∑ x ∈ u, s.fee (f x)

def spare : ℝ := (Fintype.card (Tray s.G s.J):ℝ) * ((s.H:ℝ)*2)

variable {s} {P Q : Promise n} {r u g : Finset (Fin n)} {x : Fin n}
  {y : s.Status} {f : Fin n → s.Status}

theorem weaken (h : s.Cert P r x y) (hq : ∀ ρ, Q ρ → P ρ) : s.Cert Q r x y := by
  cases y with
  | inl v => exact ⟨h.1,fun ρ hρ => h.2 ρ (hq ρ hρ)⟩
  | inr k => exact Window.weaken h hq



theorem fee_nn (h : s.Cert P r x y) : 0 ≤ s.fee y := by
  cases y with
  | inl v =>
    change s.cut < v.len s.w s.X ∧ _ at h
    have hl := s.cp.trans h.1
    exact add_nonneg (lg_nonneg ((s.wt.trans s.wc).trans h.1.le)) (s.pos hl).le
  | inr k => exact Nat.cast_nonneg _

theorem stop_correct (h : s.Cert P r x y) : Window P r x (s.stop y) s.m := by
  cases y with
  | inl v =>
    change s.cut < v.len s.w s.X ∧ _ at h
    apply Window.of_real (v.lo_nn s.wp) (L := v.len s.w s.X)
    · exact fun ρ hρ => ⟨(h.2 ρ hρ).1,(h.2 ρ hρ).2.le⟩
    · have hl := s.cp.trans h.1
      exact lg_ceil_pow (by positivity)
  | inr k => exact h

theorem stop_le (h : s.Cert P r x y) :
    (s.stop y:ℝ) ≤ s.fee y + ∑ v : Tray s.G s.J, if y = .inl v then (2:ℝ) else 0 := by
  cases y with
  | inl v =>
    change s.cut < v.len s.w s.X ∧ _ at h
    have hl := s.cp.trans h.1
    have he := finishCost_le hl s.Xp (s.xwc.trans h.1.le) s.w_big
    simp only [stop,fee,charge,Sum.inl.injEq,sum_ite_eq,mem_univ,ite_true]
    have hu := s.u1
    unfold unit at hu
    linarith [s.pos hl,div_le_div_of_nonneg_right (by norm_num : (4:ℝ) ≤ 5) s.Xp.le]
  | inr k => simp [stop,fee]

theorem last (hs : Known P r) (hu : Disjoint r u) (hm : u.card = s.m)
    (hf : ∀ x ∈ u, s.Cert P r x (f x))
    (hlast : ∀ v : Tray s.G s.J, (u.filter (fun x => f x = .inl v)).card ≤ s.H)
    {b : ℝ} (cont : ∀ Q : Promise n, (∀ ρ, Q ρ → P ρ) → Known Q (r ∪ u) → CanSort Q b) :
    CanSort P (b + s.Φ u f + s.spare) := by
  have hw (x : Fin n) (hx : x ∈ u) : Window P r x (s.stop (f x)) u.card := by
    rw [hm]
    exact stop_correct (hf x hx)
  apply (insert_many hu hs (fun x => s.stop (f x)) hw cont).mono (fun _ h => h)
  have he := sum_le_sum (s := u) (fun x hx => stop_le (hf x hx))
  rw [sum_add_distrib, sum_comm (s := u) (t := univ)] at he
  have he' : (∑ v : Tray s.G s.J, ∑ x ∈ u, if f x = .inl v then (2:ℝ) else 0) ≤ s.spare := by
    calc
      _ ≤ ∑ _v : Tray s.G s.J, (s.H:ℝ)*2 := by
        apply sum_le_sum
        intro v _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hlast v)) (by norm_num)
      _ = _ := by simp [spare]
  unfold Φ
  linarith

/-- Convert a ticket on a reachable branch to a new pending cell or to
a search reservation. This is done uniformly over all orders on that branch. -/
theorem renew {v : Tray s.G s.J} {z : Ticket}
    (hh : s.cut ≤ v.len s.w s.X)
    (hz : z.Valid (v.len s.w s.X) (s.c.rate*s.B (v.len s.w s.X)) s.c.p)
    (hw : ∀ ρ, Q ρ → v.lo s.w + z.lo ≤ (gap r x ρ:ℝ) ∧
                    (gap r x ρ:ℝ) < v.lo s.w + z.lo + z.len) :
    ∃ y : s.Status, s.Cert Q r x y ∧
      s.fee y ≤ z.charge (v.len s.w s.X) (s.B (v.len s.w s.X)) s.θ + s.credit (v.len s.w s.X) + s.unit := by
  have hd := s.wide hh (v.len_le s.wp s.X) hz
  have hp := s.wp.trans_le (s.xw.trans hd)
  have ha := add_nonneg (v.lo_nn s.wp) hz.1
  cases hk : z.mark with
  | some k =>
    refine ⟨.inr k,?_,?_⟩
    · exact Window.of_real ha (fun ρ hρ => ⟨(hw ρ hρ).1,(hw ρ hρ).2.le⟩)
        (s.marked hh (v.len_le s.wp s.X) hz hk)
    · simp only [fee,Ticket.charge,hk]
      exact (le_add_of_nonneg_right (s.credit_nn _)).trans (le_add_of_nonneg_right s.up.le)
  | none =>
    have he : s.charge z.len ≤ z.charge (v.len s.w s.X) (s.B (v.len s.w s.X)) s.θ + s.credit (v.len s.w s.X) := by
      simp only [Ticket.charge,hk,charge,add_assoc]
      exact add_le_add_right (s.supports hp (by linarith only [hz.1,hz.2.1])) _
    suffices h : ∃ y : s.Status, s.Cert Q r x y ∧ s.fee y ≤ s.charge z.len + s.unit by
      obtain ⟨y,hy,he'⟩ := h
      exact ⟨y,hy,he'.trans (add_le_add_left he _)⟩
    rcases le_or_gt z.len s.cut with hs|hs
    · refine ⟨.inr (finishCost z.len s.m),?_,?_⟩
      · exact Window.of_real ha (fun ρ hρ => ⟨(hw ρ hρ).1,(hw ρ hρ).2.le⟩)
          (lg_ceil_pow (by positivity))
      · simp only [fee,charge,unit]
        linarith [finishCost_le hp s.Xp hd s.w_big,s.finish hp hs,div_le_div_of_nonneg_right (by norm_num : (4:ℝ) ≤ 5) s.Xp.le]
    · have hhi : v.lo s.w + z.lo + z.len ≤ (s.G:ℝ)*s.w := by
        rw [add_assoc]
        exact (add_le_add_right hz.2.1 (v.lo s.w)).trans (v.inside s.w s.X)
      obtain ⟨v',h₁,h₂,h₃,h₄⟩ := Tray.cover s.wp s.X1 s.logsize ha hd hhi
      refine ⟨.inl v',⟨hs.trans_le h₃,fun ρ hρ => ⟨h₁.trans (hw ρ hρ).1,?_⟩⟩,?_⟩
      · exact (hw ρ hρ).2.trans_le h₂
      · simp only [fee,charge,unit]
        linarith only [s.anti hp h₃,h₄]

end
end Sorting.Pooling.Frame
