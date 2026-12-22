module

public import RangeMode.FiberGraph

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

namespace Graph

def touches (g : Graph) (x e : Nat) := g.u e = x ∨ g.v e = x
def nbr (g : Graph) (x e : Nat) := if g.u e = x then g.v e else g.u e
def atV (g : Graph) (x : Nat) (E : Bag) :=
  E.filter fun e => decide (g.u e=x ∨ g.v e=x)
def away (g : Graph) (x : Nat) (E : Bag) :=
  E.filter fun e => !(decide (g.u e=x ∨ g.v e=x))

theorem touch {g : Graph} {x e : Nat} {E : Bag} : e ∈ g.atV x E ↔ e ∈ E ∧ g.touches x e := by
  simp [atV,touches]

theorem ends {g : Graph} {x e : Nat} (h : g.touches x e) :
    (g.u e=x ∧ g.v e=g.nbr x e) ∨ (g.v e=x ∧ g.u e=g.nbr x e) := by
  unfold touches at h; unfold nbr; split <;> omega

theorem symmetric {g : Graph} {x e : Nat} (h : g.touches x e) :
    g.touches (g.nbr x e) e ∧ g.nbr (g.nbr x e) e=x := by
  unfold touches at *; unfold nbr; split <;> split <;> omega

structure Core (g : Graph) (d : Nat) where
  E : Bag
  V : Bag
  root : Nat
  uniq : E.Nodup
  src : root ∈ V
  valid : ∀ x ∈ V, x < g.S
  ok : ∀ e ∈ E, e < g.N ∧ g.u e ∈ V ∧ g.v e ∈ V
  deg : ∀ x ∈ V, d < (g.atV x E).length

theorem prune {g : Graph} {d : Nat} (h : d*g.S < g.N) : Nonempty (g.Core d) := by
  suffices aux : ∀ n, ∀ E V : Bag, E.Nodup → V.length ≤ n → (∀ x ∈ V, x < g.S) →
      (∀ e ∈ E, e < g.N ∧ g.u e ∈ V ∧ g.v e ∈ V) → d*V.length < E.length → Nonempty (g.Core d) by
    refine aux g.S (List.range g.N) (List.range g.S) List.nodup_range (by simp)
      (fun _ => List.mem_range.mp) ?_ (by simpa)
    intro e he
    have hm := List.mem_range.mp he
    exact ⟨hm,List.mem_range.mpr (g.fu _ hm),List.mem_range.mpr (g.fv _ hm)⟩
  intro n
  induction n with
  | zero =>
    intro E V _ hl _ he hh
    obtain ⟨e,hm⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt hh)
    have := List.length_pos_of_mem (he e hm).2.1; omega
  | succ n ih =>
    intro E V hu hl hv he hh
    by_cases hr : ∃ x ∈ V, (g.atV x E).length ≤ d
    · obtain ⟨x,hx,hq⟩ := hr
      have hp := List.length_pos_of_mem hx
      refine ih (g.away x E) (V.erase x) (List.Nodup.sublist List.filter_sublist hu)
        (by rw [List.length_erase_of_mem hx]; omega)
        (fun _ hg => hv _ (List.erase_sublist.subset hg)) ?_ ?_
      · intro e hem
        simp only [away,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not] at hem
        obtain ⟨hn,h₁,h₂⟩ := he e hem.1
        exact ⟨hn,(List.mem_erase_of_ne (fun h => hem.2 (Or.inl h))).mpr h₁,
          (List.mem_erase_of_ne (fun h => hem.2 (Or.inr h))).mpr h₂⟩
      · have ha : (g.atV x E).length+(g.away x E).length=E.length := halves E _
        have hs : V.length=(V.erase x).length+1 := by rw [List.length_erase_of_mem hx]; omega
        rw [hs,Nat.mul_succ] at hh
        omega
    · obtain ⟨e,hm⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt hh)
      exact ⟨⟨E,V,g.u e,hu,(he e hm).2.1,hv,he,fun x hx =>
        Nat.lt_of_not_ge (fun hn => hr ⟨x,hx,hn⟩)⟩⟩

end Graph

end RangeMode.Fiber
