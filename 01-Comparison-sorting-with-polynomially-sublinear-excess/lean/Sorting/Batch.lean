module

public import Sorting.State

@[expose] public section

/-!
# Termination and worst-case cost of repeated rounds
-/

namespace Sorting.Scale
open Finset
noncomputable section

variable {n : ℕ} {c : Params} {s : Scale c} {r u g : Finset (Fin n)}
  {P : Promise n} {f : Fin n → s.Status} {v : Cell s.grid}

open Allowance
variable (a : Allowance s)

theorem refresh {z : Params} {θ : ℝ} (st : Step s a.value (v.len s.w) z θ) (hg : g ⊆ u)
    (hf : ∀ x ∈ u, s.Cert P r x (f x))
    (hev : ∀ x ∈ g, f x = .inl v)
    (hL : s.cut < v.len s.w) {Q : Promise n} (hq : ∀ ρ, Q ρ → P ρ)
    {o : ↥g → Ticket} {d : ℕ} (hok : ValidRound z θ (v.len s.w) (a.value (v.len s.w)) o d)
    (hw : ∀ ρ, Q ρ → ∀ i : ↥g, v.lo s.w + (o i).lo ≤ (gap r i ρ:ℝ) ∧
            (gap r i ρ:ℝ) < v.lo s.w + (o i).lo + (o i).len) :
    ∃ f' : Fin n → s.Status, (∀ x ∈ u, s.Cert Q r x (f' x)) ∧
      ∀ j, ValidRound z θ (v.len s.w) (a.value (v.len s.w)) o j →
        (j:ℝ) + a.Φ u f' ≤ a.Φ u f - g.card * s.unit := by
  have hn (i : ↥g) := renew (s := s) (n := n) (r := r) (Q := Q) (z := o i) (x := i.val) (v := v) a st hL.le
    (hok.1 i) (fun ρ hρ => hw ρ hρ i)
  choose y hy hy' using hn
  let f' (x : Fin n) := if h : x ∈ g then y ⟨x,h⟩ else f x
  refine ⟨f',?_,?_⟩
  · intro x hx
    dsimp only [f']
    split
    · exact hy _
    · exact weaken (hf x hx) hq
  have unchanged : ∑ x ∈ u \ g, a.fee (f' x) = ∑ x ∈ u \ g, a.fee (f x) := by
    apply sum_congr rfl
    intro x hx
    simp only [f',dite_eq_right (mem_sdiff.mp hx).2]
  have orig : ∑ x ∈ g, a.fee (f x) = (g.card:ℝ) * a.charge (v.len s.w) := by
    calc
      _ = ∑ _x ∈ g, a.charge (v.len s.w) := by
        apply sum_congr rfl
        intro x hx
        rw [hev x hx,fee]
      _ = _ := by simp
  have add : ∑ x ∈ g, a.fee (f' x) ≤
      (∑ i, (o i).charge (v.len s.w) (a.value (v.len s.w)) θ) + g.card * s.unit := by
    rw [← sum_coe_sort g (fun i => a.fee (f' i))]
    have h := sum_le_sum (s := univ) (fun i _ => hy' i)
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at h
    apply le_of_eq_of_le _ h
    apply sum_congr rfl
    intro i _
    dsimp only [f']
    rw [dite_eq_left i.property]
  intro j hj
  have hcost := hj.2
  rw [Fintype.card_coe] at hcost
  have hpr := mul_le_mul_of_nonneg_left
    st.decrease
    (Nat.cast_nonneg (α := ℝ) g.card)
  unfold Φ
  rw [← sum_sdiff hg, ← sum_sdiff (f := fun i => a.fee (f i)) hg,unchanged,orig,Allowance.charge]
  linarith

theorem block (hr : Known P r) (hu : Disjoint r u)
    (hf : ∀ x ∈ u, s.Cert P r x (f x))
    (hg : g ⊆ u) (hev : ∀ x ∈ g, f x = .inl v) (hlarge : s.X < g.card) :
    ∃ (t : Tree (Pair n) (↥g → Ticket)) (st : (↥g → Ticket) → Fin n → s.Status),
      (∀ o, ∀ x ∈ u, s.Cert (fun ρ => P ρ ∧ t.run (answer ρ) = o) r x (st o x)) ∧
      ∀ ρ, P ρ → (t.depth (answer ρ):ℝ) + a.Φ u (st (t.run (answer ρ))) ≤
        a.Φ u f - s.unit := by
  have hcert (x) (hx : x ∈ g) : s.Cert P r x (.inl v) := hev x hx ▸ hf x (hg hx)
  have hp : 0 < g.card := (Nat.zero_le _).trans_lt hlarge
  obtain ⟨x,hx⟩ := card_pos.mp hp
  have hL : s.cut < v.len s.w := (hcert x hx).1
  have hl := s.cp.trans hL
  obtain ⟨z,θ,cap,hc,hm,h₁,h₂,hs⟩ := a.localRound _ hL.le (v.len_le s.wp)
  obtain ⟨t,ht⟩ := hc.simulate hr (disjoint_of_subset_right hg hu)
    hm (a.pos hl) h₁ h₂ (hs.ample.trans (Nat.cast_le.mpr hlarge.le))
    (a := v.lo s.w) (fun ρ hρ i hi => (hcert i hi).2 ρ hρ)
  let Q (o : ↥g → Ticket) (ρ : Rank n) := P ρ ∧ t.run (answer ρ) = o
  have next (o : ↥g → Ticket) : ∃ f' : Fin n → s.Status,
      (∀ x ∈ u, s.Cert (Q o) r x (f' x)) ∧
      ∀ ρ, Q o ρ → (t.depth (answer ρ):ℝ) + a.Φ u f' ≤ a.Φ u f - s.unit := by
    by_cases h : ∃ ρ, Q o ρ
    · obtain ⟨ρ,hρ⟩ := h
      have hh : ∀ ρ, Q o ρ → ValidRound z θ (v.len s.w) (a.value (v.len s.w)) o
          (t.depth (answer ρ)) := fun ρ h => h.2 ▸ (ht ρ h.1).1
      have hw (ρ) (h : Q o ρ) : ∀ i : ↥g, v.lo s.w + (o i).lo ≤ (gap r i ρ:ℝ) ∧
          (gap r i ρ:ℝ) < v.lo s.w + (o i).lo + (o i).len := by
        rw [← h.2]
        exact (ht ρ h.1).2
      obtain ⟨f',hc',hcost⟩ := refresh a hs hg hf hev hL (Q := Q o) (fun _ h => h.1) (hh ρ hρ) hw
      refine ⟨f',hc',fun ρ' hρ' => ?_⟩
      have hunit := le_mul_of_one_le_left s.up.le (show 1 ≤ (g.card:ℝ) by exact_mod_cast hp)
      exact (hcost _ (hh ρ' hρ')).trans (sub_le_sub_left hunit _)
    · exact ⟨f,fun x hx => weaken (hf x hx) (fun _ h => h.1),fun ρ hρ => (h ⟨ρ,hρ⟩).elim⟩
  choose st hst hd using next
  exact ⟨t,st,hst,fun ρ hρ => hd _ ρ ⟨hρ,rfl⟩⟩


/-- The count parameter bounds the potential in units of the minimum
decrease. It proves termination even if the compiled step uses zero tests. -/
theorem loop (hu : Disjoint r u) (hm : u.card = s.m)
    (hr : Known P r) (hf : ∀ x ∈ u, s.Cert P r x (f x))
    {b : ℝ} (cont : ∀ Q : Promise n, (∀ ρ, Q ρ → P ρ) → Known Q (r ∪ u) → CanSort Q b)
    (k : ℕ) (hk : a.Φ u f < k*s.unit) : CanSort P (b + a.Φ u f + s.spare) := by
  induction k generalizing P f with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hk
    exact False.elim ((not_le.mpr hk) (sum_nonneg (fun x hx => fee_nn a (hf x hx))))
  | succ k ih =>
    by_cases h : ∀ v : Cell s.grid, (u.filter (fun x => f x = .inl v)).card ≤ s.X
    · exact last a hr hu hm hf h cont
    push Not at h
    obtain ⟨v,hv⟩ := h
    let g := u.filter (fun x => f x = .inl v)
    obtain ⟨t,st,hst,hd⟩ := block a hr hu hf (g := g) (v := v) (filter_subset _ _)
      (fun _ h => (mem_filter.mp h).2) hv
    apply CanSort.step t (fun o => b + a.Φ u (st o) + s.spare)
    · intro ρ hρ
      linarith [hd ρ hρ,s.up]
    intro o
    let Q : Promise n := fun ρ => P ρ ∧ t.run (answer ρ) = o
    by_cases hp : ∃ ρ, Q ρ
    · obtain ⟨ρ,hρ,he⟩ := hp
      have hstep := hd ρ hρ
      rw [he] at hstep
      rw [Nat.cast_succ] at hk
      apply ih (hr.weaken (Q := Q) (fun _ h => h.1)) (hst o)
      · exact fun R h hR => cont R (fun ρ hh => (h ρ hh).1) hR
      · linarith [Nat.cast_nonneg (α := ℝ) (t.depth (answer ρ))]
    · exact CanSort.empty hp

/-- Initializing all batch labels in the full cell gives a uniform bound.
The terminal charge includes the worst case for all small cells. -/
theorem batch_priced (hu : Disjoint r u) (hm : u.card = s.m)
    (hr : Known P r) (hN : s.N = r.card + (1:ℝ)) {b : ℝ}
    (cont : ∀ Q : Promise n, (∀ ρ, Q ρ → P ρ) → Known Q (r ∪ u) → CanSort Q b) :
    CanSort P (b + s.m * (lg (r.card + 1:ℝ) + a.value s.N) + s.spare) := by
  let f : Fin n → s.Status := fun _ => .inl (Cell.full s.grid)
  have hf (x) (_ : x ∈ u) : s.Cert P r x (f x) := by
    simp only [f,Cert,Cell.full_len,Cell.full_lo,zero_add]
    refine ⟨s.cn,fun ρ _ => ⟨Nat.cast_nonneg _,?_⟩⟩
    change (gap r x ρ:ℝ) < s.N
    rw [hN]
    exact lt_of_le_of_lt (Nat.cast_le.mpr (gap_le_card r x ρ)) (lt_add_one _)
  obtain ⟨k,hk⟩ := exists_nat_gt (a.Φ u f / s.unit)
  have h := loop a hu hm hr hf cont k ((div_lt_iff₀ s.up).mp hk)
  have hphi : a.Φ u f = s.m * (lg (r.card + 1:ℝ) + a.value s.N) := by
    simp only [Φ,f,fee,Cell.full_len,sum_const,nsmul_eq_mul,hm]
    change (s.m:ℝ)*a.charge s.N = _
    rw [Allowance.charge,hN]
  rwa [hphi] at h

theorem batch (hc : ContinuousRound c s.θ) (hu : Disjoint r u) (hm : u.card = s.m)
    (hr : Known P r) (hN : s.N = r.card + (1:ℝ)) {b : ℝ}
    (cont : ∀ Q : Promise n, (∀ ρ, Q ρ → P ρ) → Known Q (r ∪ u) → CanSort Q b) :
    CanSort P (b + s.m * (lg (r.card + 1:ℝ) + 1/(s.t:ℝ)) + s.spare) := by
  have h := batch_priced (ordinary s hc) hu hm hr hN cont
  change CanSort P (b + s.m * (lg (r.card + 1:ℝ) + s.B s.N) + s.spare) at h
  rwa [s.B_start] at h

end
end Sorting.Scale
