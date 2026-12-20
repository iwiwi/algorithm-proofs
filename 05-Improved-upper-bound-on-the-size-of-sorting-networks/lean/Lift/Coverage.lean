module

public import Lift.Partition

/-! # The 1,205 slab and history checks -/
@[expose] public section

namespace VariableTree.Analysis

open DarbouxLog QReal SubtreeBudgetLog SubtreeBudget SubtreeBudgetWords SubtreeBudgetTree SubtreeBudgetNet SubtreeBudgetPerm SubtreeBudgetSplit SubtreeBudgetComb SubtreeBudgetProb Profiles Profiles.Sampling

namespace Sweep

/-- The first 240 endpoints are the data knots, followed by 65.
They give 240 ordinary slabs. The last job in each history is
the reciprocal chart, including x=65. Both orientations are checked. -/
structure Certificate (w : Strip.Units) (c : Sheet) where
  knots : Fin 241 → Rat
  start : knots 0=1
  finish : knots 240=65
  ordered : ∀ i : Fin 240, knots i.castSucc ≤ knots i.succ
  z : Rat
  end_tail : 1≤65*z
  regular : ∀ (i : Fin 240) h r,
    Cover w c h false r (slab (knots i.castSucc) (knots i.succ)) (fun _ => True)
  terminal : ∀ h r, Cover w c h true r (slab 0 z) (fun _ => True)

variable {w : Strip.Units} {c : Sheet} {p d : Rat}

theorem segment {n : Nat} (v : Fin (n+1) → QReal) (x : QReal)
    (hi : 0<n) (hx : v 0≤x) (hx' : x≤v (Fin.last n)) :
    ∃ i : Fin n, v i.castSucc≤x ∧ x≤v i.succ := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact ⟨0,hx,hx'⟩
    | succ m =>
      rcases total (v (Fin.last (m+1)).castSucc) x with h|h
      · exact ⟨Fin.last (m+1),h,hx'⟩
      obtain ⟨i,hl,hr⟩ := ih (fun i => v i.castSucc) (by omega) hx h
      exact ⟨i.castSucc,hl,hr⟩

theorem Certificate.decisions (e : Certificate w c) : StepCost.Decisions w c.family := by
  refine ⟨c.rows,?_⟩
  rintro h p hp hp' A ⟨i,j,rfl⟩ d hd hd'
  obtain ⟨r,hr⟩ : ∃ r : Bool, if r then 1/2≤p+d else p+d≤1/2 := by
    rcases Rat.le_total (a:=p+d) (b:=1/2) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  rcases total (-ln p) (ofRat 65*ln 2) with normal|tail
  · let v := fun i => ofRat (e.knots i)*ln 2
    have h₀ : v 0 ≤ -ln p := by
      simp only [v,e.start,embed_one]
      have := density hp hp'
      grind
    have h₁ : -ln p ≤ v (Fin.last 240) := by
      change -ln p ≤ ofRat (e.knots 240)*ln 2
      rwa [e.finish]
    obtain ⟨k,hk,hk'⟩ := segment v _ (by decide) h₀ h₁
    exact (e.regular k h r).point
      ⟨hp,hp',hd,hd',hk,hk',by change p*0≤d;grind,by change d≤p*1;grind,hr,by simp⟩ trivial j
  · obtain ⟨hl,hu⟩ := reservoir e.end_tail hp hp' tail
    exact (e.terminal h r).point
      ⟨hp,hp',hd,hd',hl,hu,by change p*0≤d;grind,by change d≤p*1;grind,hr,fun _ => tail⟩ trivial j

end Sweep

universe v

/-- Alternative interface for a verified family of finite rectangle
trees. This does not assert the supplied trees or data pass their
tests. Every numerical hypothesis is in a box, a sheet or the units. -/
theorem all_widths_of_certificate (h : ∃ w c, Nonempty (Sweep.Certificate w c)) :
    ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ∃ g : List (Nat × Nat),
      (∀ p ∈ g, p.1 < p.2 ∧ p.2 < n) ∧
      (∀ m : Nat, n ≤ 2^m → 100*g.length ≤ 667*n*m + C*n) ∧
      ∀ (β : Type v) [LE β] [Std.IsLinearOrder β] (x : Nat → β),
        ∀ i j, i ≤ j → j < n → Ordered.run g x i ≤ Ordered.run g x j := by
  obtain ⟨w,c,⟨r⟩⟩ := h
  exact all_widths_of_decisions ⟨w,c.family,r.decisions⟩

end VariableTree.Analysis
