module

public import Diameter.Skeleton

@[expose] public section

/-!
# Distinct terminal incidences, not clique arc counts

Double-count the pairs (vertex, handle). An upper bound of k on
terminals per handle suffices even for dense cliques or repeated
component numbers. A seed has only two endpoints.
-/

namespace Diameter.Search.SeedArray

open Planar.Credit Planar.QCircuit Engine

variable {n h k : Nat} {a : Array Block} {jobs : Jobs}

theorem total_hits (l : List Nat) (p : Nat → Bool) :
    total (fun x => if p x then 1 else 0) l = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases e : p x <;> simp [total,e,ih,Nat.add_comm]

theorem append_count (l r : List Nat) (p : Nat → Nat) :
    total p (l++r) = total p l+total p r := by
  induction l <;> simp [total, *,Nat.add_assoc]

def Sparse (a : Array Block) (k : Nat) :=
  ∀ j, j < a.size → ∃ l : List Nat, l.length ≤ k ∧ ∀ v, Touch (load a j) v → v ∈ l

theorem counts (index : Indexed (load (skeleton a n)) jobs h n)
    (few : Sparse a k) : Law.count jobs n ≤ k*a.size+2*n := by
  let used (v j : Nat) := decide (j ∈ Engine.jobs jobs v)
  let mark (v j : Nat) : Nat := if used v j then 1 else 0
  let all := List.range a.size ++ (List.range n).map (fun x => a.size+x)
  let vs := List.range (n+1)
  have sub (v : Nat) (m : v ∈ vs) :
      (Engine.jobs jobs v).length ≤ total (mark v) all := by
    have hv := Nat.le_of_lt_succ (List.mem_range.mp m)
    rw [show total (mark v) all = (all.filter (used v)).length from
      total_hits all _]
    apply (index.once _ hv).length_le_of_subset
    intro j mj
    have e := (index.index v hv j).mp mj
    have bound : j < a.size+n := by
      apply Classical.byContradiction
      intro no
      have k : (skeleton a n).size ≤ j := by rw [skeleton,extend_size]; omega
      rw [outside k] at e
      simp [Touch] at e
    apply List.mem_filter.mpr
    refine ⟨List.mem_append.mpr ?_,by simp [used,mj]⟩
    by_cases small : j < a.size
    · exact .inl (List.mem_range.mpr small)
    exact .inr (List.mem_map.mpr ⟨j-a.size,List.mem_range.mpr (by omega),by omega⟩)
  have column (j : Nat) (l : List Nat)
      (bound : ∀ v, Touch (load (skeleton a n) j) v → v ∈ l) :
      total (fun v => mark v j) vs ≤ l.length := by
    rw [show total (fun v => mark v j) vs = (vs.filter (fun v => used v j)).length from
      total_hits vs (fun v => used v j)]
    apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
    intro v m
    obtain ⟨mv,hv⟩ := List.mem_filter.mp m
    have hit : j ∈ Engine.jobs jobs v := of_decide_eq_true hv
    exact bound v ((index.index v (Nat.le_of_lt_succ (List.mem_range.mp mv)) j).mp hit)
  have upper := total_le vs _ _ sub
  rw [total_swap vs all mark,append_count,total_map] at upper
  apply Nat.le_trans upper
  apply Nat.add_le_add
  · have part := total_bound (List.range a.size) (w:=fun j => total (fun v => mark v j) vs)
      (c:=k) (by
        intro j m
        have hj := List.mem_range.mp m
        obtain ⟨l,small,inside⟩ := few _ hj
        exact Nat.le_trans (column j l (by rw [skeleton,front hj]; exact inside)) small)
    simpa using part
  · have part := total_bound (List.range n) (w:=fun j => total (fun v => mark v (a.size+j)) vs)
      (c:=2) (by
        intro j m
        have hj := List.mem_range.mp m
        apply column _ [n,j]
        rw [skeleton,back (by omega),Nat.add_sub_cancel_left,ite_eq_left hj]
        simp [stem,Touch,eq_comm])
    simpa using part

theorem charge (index : Indexed (load (skeleton a n)) jobs h n)
    (few : Sparse a k) (w : Nat) :
    Law.charge jobs n h (Memo.fee w) ≤
      1+5*(n+1)+Law.notifyFee h (Memo.fee w)*(k*a.size+2*n) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (counts index few)) _

end Diameter.Search.SeedArray
