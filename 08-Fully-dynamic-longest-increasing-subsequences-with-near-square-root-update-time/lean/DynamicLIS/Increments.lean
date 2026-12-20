module

public import DynamicLIS.Splice

@[expose] public section

/-! A single jump is changed down one path. Rank curves for static start
groups have exactly the same semantics as their sorted list versions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
namespace Jumps
variable {α β : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def bump (x : α) (k : Nat) : Tree α β → Counts → Paid Counts
  | .tip ..,.leaf n => .unit (.leaf (n+k))
  | .fork z l r _,.node _ a b =>
    if x < z then (bump x k l a).map (pair · b)
    else (bump x k r b).map (pair a ·)
  | _,a => .unit a

structure Bumped (x : α) (k : Nat) (s : Tree α β) (a : Counts) (v : Paid Counts) : Prop where
  align : Aligned s v.val
  total : mass v.val = mass a + k
  scores : ∀ y, atKey s v.val y = atKey s a y + if x ≤ y then k else 0
  work : v.work ≤ s.depth + 1

theorem bump_ok {x : α} (k : Nat) {s : Tree α β} {a : Counts}
    (ha : Aligned s a) (hx : x ∈ s.keys) :
    Bumped x k s a (bump x k s a) := by
  induction ha with
  | nil => simp [Tree.keys] at hx
  | @tip z v n =>
    have he := List.mem_singleton.mp hx
    subst z
    refine ⟨.tip,rfl,?_,Nat.le_refl _⟩
    intro y
    simp only [bump,Paid.unit,at_tip]
    split <;> omega
  | @fork z l r v a b p ha hb il ir =>
    have eq : bump x k (.fork z l r v) (pair a b) =
        if x < z then (bump x k l a).map (pair · b)
        else (bump x k r b).map (pair a ·) := by
      simp only [bump,pair]
    rw [Tree.keys,List.mem_append] at hx
    rw [eq]
    split
    · rename_i hxz
      specialize il (hx.resolve_right (p.left hxz))
      have ht := il.total
      refine ⟨.fork p il.align hb,?_,?_,?_⟩
      · simp only [Paid.map,mass_pair]
        omega
      · intro y
        simp only [Paid.map,at_fork]
        split
        · exact il.scores _
        · rename_i hy
          rw [ite_eq_left (Std.le_trans (Std.le_of_lt hxz) (Std.not_lt.mp hy))]
          omega
      · have := il.work
        simp only [Paid.map,Tree.depth]
        omega
    · rename_i hxz
      specialize ir (hx.resolve_left (p.right hxz))
      refine ⟨.fork p ha ir.align,?_,?_,?_⟩
      · simp only [Paid.map,mass_pair,ir.total,Nat.add_assoc]
      · intro y
        simp only [Paid.map,at_fork]
        split
        · rename_i hy
          rw [ite_eq_right (fun h => hxz (Std.lt_of_le_of_lt h hy)), Nat.add_zero]
        · rw [ir.scores,Nat.add_assoc]
      · have := ir.work
        simp only [Paid.map,Tree.depth]
        omega

def zeros : Tree α β → Counts
  | .fork _ l r _ => pair (zeros l) (zeros r)
  | _ => .leaf 0

structure Encodes (s : Tree α β) (c : Counts) (v : List α) : Prop where
  align : Aligned s c
  eq : ∀ y, atKey s c y = rank v (.le y)

theorem zeros_mass (s : Tree α β) : mass (zeros s) = 0 := by
  induction s with
  | nil | tip => rfl
  | fork _ _ _ _ il ir => rw [zeros,mass_pair,il,ir]

theorem zeros_ok {w : List α} {s : STree α} (hs : Static w s) : Encodes s (zeros s) [] := by
  have h : Aligned s (zeros s) := by
    induction hs with
    | nil => exact .nil
    | tip => exact .tip
    | fork p _ _ _ il ir => exact .fork p il ir
  refine ⟨h,?_⟩
  intro y
  have := h.le y
  rw [zeros_mass] at this
  exact Nat.eq_zero_of_le_zero this

theorem Encodes.cons {s : Tree α β} {c : Counts} {v : List α}
    (h : Encodes s c v) {x : α} (hx : x ∈ s.keys) :
    Encodes s (bump x 1 s c).val (x::v) := by
  have hc := bump_ok 1 h.align hx
  refine ⟨hc.align,?_⟩
  intro y
  simp only [hc.scores,h.eq,rank_cons,Cut.le_test]

theorem Encodes.merge_of {s : Tree α β} {a b : Counts} {u v w l r : List α} {h : Nat}
    (ha : Encodes s a u) (hb : Encodes s b v) (hl : Group w l u) (hr : Group w r v)
    (hs : Sep l r) (hn : w.length < 2^h) :
    Encodes s (combine a b 0).val (merge h u v).val ∧
    (combine a b 0).work ≤ s.depth + 1 := by
  have ht : Rising (beats u v) := hl.cross hr hs
  have hc : Cross s a b 0 := by
    intro x y hxy
    simp only [Nat.zero_add,ha.eq,hb.eq]
    exact fun h => (beats_iff _ _ _).mp (ht hxy ((beats_iff _ _ _).mpr h))
  have hp := combine_ok ha.align hb.align hc
  refine ⟨⟨hp.align,?_⟩,hp.work⟩
  intro y
  rw [merge_rank hr.sorted (Nat.lt_of_le_of_lt hr.length hn) ht]
  simpa only [Nat.zero_add,ha.eq,hb.eq] using hp.scores y

end Jumps
end DynamicLIS
