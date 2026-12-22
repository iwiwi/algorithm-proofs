module
public import Planar.HNodes
public import Planar.Cuttings

@[expose] public section

namespace Planar.SCPU.Heap
open Cell Credit QCircuit

def chain (z : Int) : List Cell :=
  if _h : z = 0 then [atom 0] else atom z :: chain (up z)
termination_by z.natAbs
decreasing_by exact up_lt _h

theorem bit_count (z : Int) : (chain z).length ≤ bits z := by
  rw [chain]
  by_cases h : z = 0
  · rw [dite_eq_left h,List.length_singleton];unfold bits;omega
  rw [dite_eq_right h,List.length_cons]
  by_cases g : 2 ≤ z.natAbs
  · have b := bit_count (up z)
    simp only [bits,up,Int.natAbs_natCast] at b
    unfold bits
    rw [Nat.log2_def,ite_eq_left g];exact Nat.add_le_add_right b _
  have a : up z = 0 := by unfold up;omega
  rw [a,chain,dite_eq_left rfl,List.length_singleton];unfold bits;omega
termination_by z.natAbs
decreasing_by exact up_lt h

theorem chain_head (z : Int) : atom z ∈ chain z := by
  rw [chain];split
  · subst z;exact List.mem_cons_self
  exact List.mem_cons_self

theorem chain_closed (z : Int) : Closed (chain z) := by
  rw [chain]
  intro x m
  by_cases g : z = 0
  · rw [dite_eq_left g,List.mem_singleton] at m
    subst x
    exact ⟨.inl (by simp [lhs]),.inl rfl⟩
  rw [dite_eq_right g] at m ⊢
  rcases List.mem_cons.mp m with rfl|n
  · exact ⟨.inr (by rw [lhs,ite_eq_right g];exact List.mem_cons_of_mem _ (chain_head _)),.inl rfl⟩
  have q := chain_closed (up z) _ n
  exact ⟨q.1.expand (List.subset_cons_of_subset _ (List.Subset.refl _)),
    q.2.expand (List.subset_cons_of_subset _ (List.Subset.refl _))⟩
termination_by z.natAbs
decreasing_by exact up_lt g

def expand : Cell → List Cell
  | .nil => []
  | .pair x y => [pair x y]
  | .atom z => chain z

theorem expand_length (L : List Cell) : (L.flatMap expand).length ≤ total size L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,total]
    refine Nat.add_le_add ?_ ih
    cases x with
    | nil | pair => exact Nat.le_refl _
    | atom z => exact bit_count z

def Held (L : List Cell) (x : Cell) :=
  covers L x ∨ ∃ z, atom z ∈ L ∧ x ∈ chain z

variable {L : List Cell} {x y : Cell}

theorem Held.mem (q : Held L x) (n : x ≠ nil) : x ∈ L.flatMap expand := by
  apply List.mem_flatMap.mpr
  rcases q with q|⟨z,v,t⟩
  · cases x with
    | nil => contradiction
    | atom z => exact ⟨_,q,chain_head _⟩
    | pair => exact ⟨_,q.1,List.mem_cons_self⟩
  exact ⟨_,v,t⟩

theorem Held.child (q : Held L x) : Held L (lhs x) ∧ Held L (rhs x) := by
  rcases q with q|⟨z,v,t⟩
  · cases x with
    | nil => exact ⟨.inl q,.inl q⟩
    | pair => exact ⟨.inl q.2.1,.inl q.2.2⟩
    | atom z =>
      refine ⟨?_,.inl True.intro⟩
      rcases (chain_closed _ _ (chain_head z)).1 with h|h
      · rw [h];exact .inl True.intro
      exact .inr ⟨z,q,h⟩
  have w (u : Cell) (k : Known (chain z) u) : Held L u := by
    rcases k with rfl|k
    · exact .inl True.intro
    exact .inr ⟨z,v,k⟩
  have u := chain_closed _ _ t
  exact ⟨w _ u.1,w _ u.2⟩

theorem rank_limit (h : x ∈ L) : rank x ≤ total rank L := by
  induction L with
  | nil => contradiction
  | cons y ys ih =>
    rw [total]
    rcases List.mem_cons.mp h with rfl|k
    · exact Nat.le_add_right ..
    exact Nat.le_trans (ih k) (Nat.le_add_left ..)

theorem backward (L : List Cell) (g : nil ∉ L) (root : Cell)
    (h : ∀ x ∈ L, x = root ∨ ∃ y ∈ L, lhs y = x ∨ rhs y = x)
    (P : Cell → Prop) (u : P root) (q : ∀ x, P x → P (lhs x) ∧ P (rhs x))
    (x : Cell) (v : x ∈ L) : P x := by
  rcases h _ v with rfl | ⟨y,m,e⟩
  · exact u
  have ne : y ≠ nil := fun a => g (a ▸ m)
  have t : rank x < rank y := by
    rcases e with rfl|rfl
    · exact left_lt ne
    exact right_lt ne
  have s := q y (backward L g root h P u q y m)
  rcases e with rfl|rfl
  · exact s.1
  exact s.2
termination_by total rank L - rank x
decreasing_by have := rank_limit m;omega

theorem live_bound (g : nil ∉ L) (d : L.Nodup) {n : Nat} (u : arena [] x n)
    (h : ∀ y ∈ L, y = x ∨ ∃ z ∈ L, lhs z = y ∨ rhs z = y) : L.length ≤ n := by
  obtain ⟨M,l,r⟩ := u
  classical
  rw [List.append_nil] at r
  refine Nat.le_trans (Cuttings.length_of_subset d (ys:=M.flatMap expand) ?_)
    (Nat.le_trans (expand_length _) l)
  intro z m
  exact (backward L g x h (Held M) (.inl r) (fun _ => Held.child) z m).mem
    (fun b => g (b ▸ m))

end Planar.SCPU.Heap
