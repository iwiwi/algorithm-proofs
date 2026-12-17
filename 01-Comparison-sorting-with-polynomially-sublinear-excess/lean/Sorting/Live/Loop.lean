module

public import Sorting.Live.Renew

@[expose] public section

/-!
# Termination and cost of insertion on a growing chain
-/

namespace Sorting.Live.Board
open Finset

noncomputable section

variable {q : Board} {n : ℕ} {P Q : Promise n} {r u v g : Finset (Fin n)}
  {f : q.Map n} {j : q.Level} {a e : ℝ} {x y : Fin n}

def allow (q : Board) := q.reserve + 1/q.t
def bill (u : Finset (Fin n)) (f : q.Map n) := Φ u f + u.card*q.allow

theorem allow_nn (q : Board) : 0 ≤ q.allow :=
  add_nonneg q.reserve_nn (one_div_pos.mpr q.pos).le

theorem execute (strategy : q.Play) (hr : Known P r) (hu : Disjoint r u)
    (hm : u.card ≤ q.m) (ht : (r.card:ℝ)+u.card ≤ q.N+q.m)
    (hc : Sound P r u f) (hs : Packed u f)
    {b : ℝ} (cont : ∀ Q : Promise n, (∀ ρ, Q ρ → P ρ) → Known Q (r ∪ u) → CanSort Q b)
    (k : ℕ) (hk : bill u f < k*(1/(q.t:ℝ))) :
    CanSort P (b + bill u f + q.leftover) := by
  induction k generalizing r u P f with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hk
    exact False.elim (hk.not_ge (add_nonneg
      (sum_nonneg (fun x hx => fee_nn (hc x hx)))
      (mul_nonneg (Nat.cast_nonneg _) q.allow_nn)))
  | succ k ih =>
    rw [Nat.cast_succ] at hk
    by_cases hp : ∃ ρ, P ρ
    case neg => exact CanSort.empty hp
    by_cases hd : due u f = ∅
    case neg =>
      obtain ⟨y,hy,d,he,a,ha⟩ := ready_item hd hc
      have hny : y ∉ r := fun h => disjoint_left.mp hu h hy
      have hl : Disjoint (insert y r) (u.erase y) :=
        disjoint_insert_left.mpr ⟨notMem_erase _ _,disjoint_of_subset_right (erase_subset _ _) hu⟩
      have hm' : (u.erase y).card ≤ q.m := (card_le_card (erase_subset _ _)).trans hm
      have hu' : ((u.erase y).card:ℝ)+1 = u.card := by exact_mod_cast card_erase_add_one hy
      have ht' : ((insert y r).card:ℝ)+(u.erase y).card ≤ q.N+q.m := by
        rw [card_insert_of_notMem hny,Nat.cast_add,Nat.cast_one]
        linarith only [hu',ht]
      set rem := b + bill u f + q.leftover
      apply (insert_budget hny d P hr a ha (b := rem-d) ?_).mono
        (fun _ h => h) (by linarith)
      intro Q hQ hR
      by_cases hp' : ∃ ρ, Q ρ
      case neg => exact CanSort.empty hp'
      obtain ⟨f',hc',hs',hf⟩ := advance hy he hny hc hs hQ hR hp'
      have hh : bill (u.erase y) f' + d ≤ bill u f - 1/q.t := by
        unfold bill
        rw [←hu',add_mul,one_mul]
        unfold allow
        linarith only [hf]
      apply (ih hR hl hm' ht' hc' hs' ?_ ?_).mono (fun _ h => h)
      · unfold rem
        linarith only [hh,one_div_pos.mpr q.pos]
      · intro R h₁ h₂
        apply cont R (fun ρ hρ => hQ ρ (h₁ ρ hρ))
        rw [insert_union,←union_insert,insert_erase hy] at h₂
        exact h₂
      · linarith only [hh,hk,Nat.cast_nonneg (α := ℝ) d]
    rcases stable_or_group u f with ha|⟨j,g,hg,hg',hb,hsmall⟩
    · apply (last hr hu hp hc hd ha
        (by linarith only [ht,Nat.cast_nonneg (α := ℝ) u.card]) cont).mono (fun _ h => h)
      unfold bill
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) u.card) q.allow_nn]
    obtain ⟨a,ha,hwin,hpre⟩ := group_input hc hg hg' hb
    obtain ⟨t,ho⟩ := strategy hr (disjoint_of_subset_right hg hu) hg' ha hwin
    let next (o : Fin n → q.Result) := replace g f (out o)
    have hpay (ρ : Rank n) (hρ : P ρ) :
        (t.depth (answer ρ):ℝ) + bill u (next (t.run (answer ρ))) ≤ bill u f - 1/q.t := by
      unfold bill next
      linarith only [refresh hg hpre (ho ρ hρ).2]
    apply CanSort.step t (fun o => b + bill u (next o) + q.leftover)
    · intro ρ hρ
      linarith only [hpay ρ hρ,one_div_pos.mpr q.pos]
    intro o
    let Q : Promise n := fun ρ => P ρ ∧ t.run (answer ρ) = o
    by_cases hq : ∃ ρ, Q ρ
    case neg => exact CanSort.empty hq
    obtain ⟨ρ,hρ⟩ := hq
    have hout (z) (hz : Q z) : ∀ x ∈ g, Good j (gap r x z) (o x) :=
      hz.2 ▸ (ho z hz.1).1
    have hc' := keep hd hc hm hg' (Q := Q) (fun _ h => h.1) hout ⟨ρ,hρ⟩
    have hs' := crowded (f' := out o) hg' hsmall hs
      (fun x hx _ hh => downward (hout ρ hρ x hx) hh)
    apply ih (hr.weaken (fun _ h => h.1)) hu hm ht hc' hs'
    · exact fun R h hR => cont R (fun ρ hh => (h ρ hh).1) hR
    · have h := hpay ρ hρ.1
      rw [hρ.2] at h
      change bill u (next o) < _
      linarith only [h,hk,Nat.cast_nonneg (α := ℝ) (t.depth (answer ρ))]


theorem begin_batch (strategy : q.Play) (hr : Known P r) (hu : Disjoint r u)
    (hm : u.card = q.m) (hN : q.N = r.card + (1:ℝ))
    {b : ℝ} (cont : ∀ Q : Promise n, (∀ ρ, Q ρ → P ρ) → Known Q (r ∪ u) → CanSort Q b) :
    CanSort P (b + q.m * q.price q.top + q.m*q.allow + q.leftover) := by
  let f : q.Map n := fun _ => .wait q.top 0 0
  have hc : Sound P r u f := by
    intro x _
    refine ⟨le_rfl,le_rfl,by rw [hm,zero_add],fun ρ _ => ⟨Nat.cast_nonneg _,?_⟩⟩
    rw [zero_add,add_zero,q.initial,hN]
    exact lt_of_le_of_lt (Nat.cast_le.mpr (gap_le_card r x ρ)) (lt_add_one _)
  have hs : Packed u f := by
    rintro j v hv ⟨a,ha⟩
    rcases eq_empty_or_nonempty v with he|he
    · rw [he,card_empty,Nat.cast_zero]
      exact mul_nonneg q.sp.le (q.dp j).le
    obtain ⟨x,hx⟩ := he
    have ht := (ha x hx).1
    simp only [f,Slot.level,ite_eq_left (q.wp q.top),Option.some.injEq] at ht
    rw [←ht,q.initial]
    exact (Nat.cast_le.mpr ((card_le_card hv).trans hm.le)).trans q.mass
  obtain ⟨k,hk⟩ := exists_nat_gt (bill u f / (1/q.t))
  have ht : (r.card:ℝ)+u.card ≤ q.N+q.m := by rw [hm,hN];linarith
  have hh := execute strategy hr hu hm.le ht hc hs cont k ((div_lt_iff₀
    (one_div_pos.mpr q.pos)).mp hk)
  have he : bill u f = q.m*q.price q.top + q.m*q.allow := by
    simp [bill,Φ,f,fee,extra,hm]
  rwa [he,←add_assoc] at hh


end
end Sorting.Live.Board
