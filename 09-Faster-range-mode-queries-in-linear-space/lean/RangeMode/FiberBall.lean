module

public import RangeMode.FiberKids

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

namespace Graph

namespace Core
variable {g : Graph} {d : Nat}

theorem expand {z : g.Core d} {k r : Nat} (hs : g.Local k) (hr : 3*r+4 < k)
    {vs : Bag} (hv : vs.Nodup) (h : ∀ x ∈ vs, z.reach r x) :
    ∃ u : Bag, u.Nodup ∧ vs.length*(d-1) ≤ u.length ∧
      ∀ y ∈ u, z.reach (r+1) y ∧ g.nbr y (z.parent y) ∈ vs := by
  induction vs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨hn,hv⟩ := List.nodup_cons.mp hv
    obtain ⟨w,hw,hl,ht⟩ := children hs hr (h x (by simp))
    obtain ⟨v,hu,hm,hc⟩ := ih hv (fun y hy => h y (by simp [hy]))
    refine ⟨w++v,?_,?_,?_⟩
    · apply List.nodup_append.mpr
      refine ⟨hw,hu,?_⟩
      intro a ha b hb he
      subst b
      exact hn ((ht a ha).2 ▸ (hc a hb).2)
    · rw [List.length_cons,Nat.succ_mul,List.length_append]; omega
    · intro y hy
      rcases List.mem_append.mp hy with h₁|h₂
      · exact ⟨(ht y h₁).1,List.mem_cons.mpr (Or.inl (ht y h₁).2)⟩
      · exact ⟨(hc y h₂).1,List.mem_cons.mpr (Or.inr (hc y h₂).2)⟩

theorem breadth {g : Graph} {d k r : Nat} (z : g.Core d) (hs : g.Local k) (hr : 3*r+1 < k) :
    ∃ vs : Bag, vs.Nodup ∧ (d-1)^r ≤ vs.length ∧ ∀ x ∈ vs, z.reach r x := by
  induction r with
  | zero => exact ⟨[z.root],by simp [reach]⟩
  | succ r ih =>
    obtain ⟨v,hv,hl,hc⟩ := ih (by omega)
    obtain ⟨u,hu,hm,hp⟩ := expand hs (by omega) hv hc
    rw [Nat.pow_succ]
    exact ⟨u,hu,Nat.le_trans (Nat.mul_le_mul_right _ hl) hm,fun _ h => (hp _ h).1⟩

end Core

theorem growth {g : Graph} {d k r : Nat} (hs : g.Local k)
    (hr : 3*r+1 < k) (hd : d*g.S < g.N) : (d-1)^r ≤ g.S := by
  obtain ⟨z⟩ := prune hd
  obtain ⟨vs,hv,hl,hm⟩ := z.breadth hs hr
  rw [← List.length_range (n := g.S)]
  exact Nat.le_trans hl (count_sub hv (fun _ h => List.mem_range.mpr (z.valid _ (Core.inside (hm _ h)))))

end Graph

end RangeMode.Fiber
