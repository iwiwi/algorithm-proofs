module
public import Reach.RadixSort

@[expose] public section

/-! Uniform implementation, charging every copy and bit extraction. -/
namespace Reach.Radix
open Word Alg Compare
variable {I J X Y : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {x y z m n j k B : Nat} {a b c : I → Nat}

variable [Store X] {L : I → Records X}

theorem read_cap (q : Quick Γ L) : Makes Γ (fun i => cap (L i)) (fun i => (L i).length) := by
  apply q.foldCopy (F:=fun k z => Nat.max k z.1) (constant _ 0)
  · intro B _ x z h t
    exact Nat.max_lt.mpr ⟨h,t.1⟩
  · exact fun _ _ _ r s => r.max s.first

theorem read_bit (p : Quick Γ a) (q : Quick Γ b) (t : TinyCost Γ b) :
    Quick Γ (fun i => zeroBit (b i) (a i)) :=
  ((quick_quot p q t).mod (constant _ 2)).eqNat (constant _ 0)

theorem one_pass (p : Quick Γ L) (q : Quick Γ b) (t : TinyCost Γ b) :
    Makes Γ (fun i => pass (b i) (L i)) (fun i => (L i).length) := by
  apply Hub.combine
  · exact p.filter (m:=fun i x => zeroBit (b i) x.1)
      (fun _ _ _ u _ e => read_bit e.first (u.get q) (Soft.reindex u t))
  · exact p.filter (m:=fun i x => !zeroBit (b i) x.1)
      (fun _ _ _ u _ e => (read_bit e.first (u.get q) (Soft.reindex u t)).neg)
  · exact Soft.point fun _ => Nat.le_succ_of_le (List.length_filter_le ..)

theorem stages {W : I → List Nat} (p : Quick Γ L) (q : Few Γ W) :
    Makes Γ (fun i => stage (L i) (W i).length) (fun i => (L i).length) := by
  let val (i : I) (u : List Nat) := (u.length,stage (L i) u.length)
  have sm : AccSmall Γ.size W val := by
    apply bounded.pair (f:=fun j : Split W => j.pre.length)
      (g:=fun j => stage (L j.home) j.pre.length)
    · obtain ⟨d,r⟩ := q.count.word.natOut
      exact ⟨d,fun j => Nat.lt_of_le_of_lt j.pre_le (r _)⟩
    exact (p.bound.reindex Split.home).subset fun j _ m => (perm _ _).mem_iff.mp m
  let w := fun i (_ : Nat) => (L i).length
  have h : ScanBody Γ W val w := by
    intro J Δ π u x l s e r k
    have t : TinyCost Δ (fun j => (u j).length) := by
      apply (Soft.reindex s q.count).weaken
      intro j; rw [←e,List.length_append]; omega
    apply ((one_pass r.second r.first t).relax (b:=fun j => w (π j) (x j))
      (fun j => Nat.le_of_eq (perm (L (π j)) (u j).length).length_eq)).join
    intro K Ω ρ f a
    exact (((f.get r.first.succ).pair a).congr (by intro i; simp [val,stage])).cost _
  apply (scan q.read sm ((constant _ 0).pair p) @h).second.slow
  apply (Soft.plus (q.count.multiplied (fun i => (L i).length))
    (Soft.chain q.count (Soft.point (by intro i; omega)))).weaken
  intro i
  rw [tally,Nat.mul_comm (W i).length]
  exact Nat.add_le_add_right (sum_bound _ _ _ (by intro x _; exact Nat.le_refl _)) _

theorem run (p : Quick Γ L) : Makes Γ (fun i => sort (L i)) (fun i => (L i).length) := by
  apply (read_cap p).join
  intro J Δ π t q
  exact stages (t.get p) (fast_halves q)

end Reach.Radix
