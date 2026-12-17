module

public import Sorting.Allowance

@[expose] public section

/-!
# Discrete batch state

The same function records pending cells and deferred searches. All searches
are deferred until no cell has enough items for another round.
-/

namespace Sorting.Scale
open Finset
noncomputable section

variable {c : Params} (s : Scale c) {n : ℕ}

abbrev Status := Cell s.grid ⊕ ℕ

def Allowance.charge {s : Scale c} (a : Allowance s) (L : ℝ) := lg L + a.value L

def Allowance.fee {s : Scale c} (a : Allowance s) : s.Status → ℝ
  | .inl v => a.charge (v.len s.w)
  | .inr k => k

def Cert (P : Promise n) (r : Finset (Fin n)) (x : Fin n) : s.Status → Prop
  | .inl v => s.cut < v.len s.w ∧ ∀ ρ, P ρ →
      v.lo s.w ≤ (gap r x ρ:ℝ) ∧ (gap r x ρ:ℝ) < v.lo s.w + v.len s.w
  | .inr k => Window P r x k s.m

def stop : s.Status → ℕ
  | .inl v => finishCost (v.len s.w) s.m
  | .inr k => k

def Allowance.Φ {s : Scale c} (a : Allowance s) (u : Finset (Fin n)) (f : Fin n → s.Status) : ℝ := ∑ x ∈ u, a.fee (f x)

def spare : ℝ := (Fintype.card (Cell s.grid):ℝ) * ((s.X:ℝ)*2)

variable {s} {P Q : Promise n} {r u g : Finset (Fin n)} {x : Fin n}
  {y : s.Status} {f : Fin n → s.Status}

theorem weaken (h : s.Cert P r x y) (hq : ∀ ρ, Q ρ → P ρ) : s.Cert Q r x y := by
  cases y with
  | inl v => exact ⟨h.1,fun ρ hρ => h.2 ρ (hq ρ hρ)⟩
  | inr k => exact Window.weaken h hq

open Allowance

variable (a : Allowance s)

theorem fee_nn (h : s.Cert P r x y) : 0 ≤ a.fee y := by
  cases y with
  | inl v =>
    change s.cut < v.len s.w ∧ _ at h
    have hl := s.cp.trans h.1
    exact add_nonneg (lg_nonneg ((s.wt.trans s.wc).trans h.1.le)) (a.pos hl).le
  | inr k => exact Nat.cast_nonneg _

theorem stop_correct (h : s.Cert P r x y) : Window P r x (s.stop y) s.m := by
  cases y with
  | inl v =>
    change s.cut < v.len s.w ∧ _ at h
    apply Window.of_real (v.lo_nn s.wp) (L := v.len s.w)
    · exact fun ρ hρ => ⟨(h.2 ρ hρ).1,(h.2 ρ hρ).2.le⟩
    · have hl := s.cp.trans h.1
      exact lg_ceil_pow (by positivity)
  | inr k => exact h

theorem stop_le (h : s.Cert P r x y) :
    (s.stop y:ℝ) ≤ a.fee y + ∑ v : Cell s.grid, if y = .inl v then (2:ℝ) else 0 := by
  cases y with
  | inl v =>
    change s.cut < v.len s.w ∧ _ at h
    have hl := s.cp.trans h.1
    have he := finishCost_le hl s.Xp (s.xwc.trans h.1.le) s.w_big
    simp only [stop,fee,Allowance.charge,Sum.inl.injEq,sum_ite_eq,mem_univ,ite_true]
    have hu := s.u1
    unfold unit at hu
    linarith [a.pos hl]
  | inr k => simp [stop,fee]

theorem last (hs : Known P r) (hu : Disjoint r u) (hm : u.card = s.m)
    (hf : ∀ x ∈ u, s.Cert P r x (f x))
    (hlast : ∀ v : Cell s.grid, (u.filter (fun x => f x = .inl v)).card ≤ s.X)
    {b : ℝ} (cont : ∀ Q : Promise n, (∀ ρ, Q ρ → P ρ) → Known Q (r ∪ u) → CanSort Q b) :
    CanSort P (b + a.Φ u f + s.spare) := by
  have hw (x : Fin n) (hx : x ∈ u) : Window P r x (s.stop (f x)) u.card := by
    rw [hm]
    exact stop_correct (hf x hx)
  apply (insert_many hu hs (fun x => s.stop (f x)) hw cont).mono (fun _ h => h)
  have he := sum_le_sum (s := u) (fun x hx => stop_le a (hf x hx))
  rw [sum_add_distrib, sum_comm (s := u) (t := univ)] at he
  have he' : (∑ v : Cell s.grid, ∑ x ∈ u, if f x = .inl v then (2:ℝ) else 0) ≤ s.spare := by
    calc
      _ ≤ ∑ _v : Cell s.grid, (s.X:ℝ)*2 := by
        apply sum_le_sum
        intro v _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hlast v)) (by norm_num)
      _ = _ := by simp [spare]
  unfold Allowance.Φ
  linarith

/-- Convert a ticket on a reachable branch to a new pending cell or to
a search reservation. This is done uniformly over all orders on that branch. -/
theorem renew {v : Cell s.grid} {z : Ticket} {d : Params} {θ : ℝ}
    (st : Step s a.value (v.len s.w) d θ)
    (hh : s.cut ≤ v.len s.w)
    (hz : z.Valid (v.len s.w) (d.rate*a.value (v.len s.w)) d.p)
    (hw : ∀ ρ, Q ρ → v.lo s.w + z.lo ≤ (gap r x ρ:ℝ) ∧
                    (gap r x ρ:ℝ) < v.lo s.w + z.lo + z.len) :
    ∃ y : s.Status, s.Cert Q r x y ∧
      a.fee y ≤ z.charge (v.len s.w) (a.value (v.len s.w)) θ + s.unit := by
  have hd := st.output hh hz
  have hp := s.wp.trans_le (s.xw.trans hd)
  have ha := add_nonneg (v.lo_nn s.wp) hz.1
  cases hk : z.mark with
  | some k =>
    refine ⟨.inr k,?_,?_⟩
    · exact Window.of_real ha (fun ρ hρ => ⟨(hw ρ hρ).1,(hw ρ hρ).2.le⟩)
        (st.marked hh hz hk)
    · simp only [fee,Ticket.charge,hk]
      exact le_add_of_nonneg_right s.up.le
  | none =>
    have he : a.charge z.len ≤ z.charge (v.len s.w) (a.value (v.len s.w)) θ := by
      simp only [Ticket.charge,hk,Allowance.charge]
      exact add_le_add_right (st.supports z.len hp) _
    suffices h : ∃ y : s.Status, s.Cert Q r x y ∧ a.fee y ≤ a.charge z.len + s.unit by
      obtain ⟨y,hy,he'⟩ := h
      exact ⟨y,hy,he'.trans (add_le_add_left he _)⟩
    rcases le_or_gt z.len s.cut with hs|hs
    · refine ⟨.inr (finishCost z.len s.m),?_,?_⟩
      · exact Window.of_real ha (fun ρ hρ => ⟨(hw ρ hρ).1,(hw ρ hρ).2.le⟩)
          (lg_ceil_pow (by positivity))
      · simp only [fee,Allowance.charge,unit]
        linarith [finishCost_le hp s.Xp hd s.w_big,a.finish hp hs]
    · have hhi : v.lo s.w + z.lo + z.len ≤ (s.grid:ℝ)*s.w := by
        rw [add_assoc]
        exact (add_le_add_right hz.2.1 (v.lo s.w)).trans
          ((v.stop s.w).le.trans (v.hi_le s.wp))
      obtain ⟨v',h₁,h₂,h₃,h₄⟩ := Cell.cover s.wp ha hp.le hhi
      refine ⟨.inl v',⟨hs.trans_le h₃,fun ρ hρ => ⟨h₁.trans (hw ρ hρ).1,?_⟩⟩,?_⟩
      · rw [Cell.stop]
        exact (hw ρ hρ).2.trans_le h₂
      · simp only [fee,Allowance.charge,unit]
        have h' := lg_pad hp (hp.trans_le h₃) s.Xp h₄ hd
        linarith [a.anti hp h₃]

end
end Sorting.Scale
