module

public import RangeMode.RunTree

@[expose] public section

namespace RangeMode.Run.Forest

variable {α : Type}

def all (ts : List (Tree α)) := ts.flatMap Tree.all

def need (m : Nat) (ts : List (Tree α)) := ts.flatMap (Tree.need m)

def visit (m : Nat) : List (Tree α) → Tree.Trace α
  | [] => ⟨[],8⟩
  | t::ts =>
    let a := t.visit m
    let b := visit m ts
    ⟨a.out ++ b.out,32+a.time+b.time⟩

theorem visit_spec {ts : List (Tree α)} (ht : ∀ t ∈ ts, t.nested)
    {m : Nat} (hm : 0 < m) :
    (visit m ts).out = need m ts ∧
    (visit m ts).time ≤ 8 + 160*ts.length + 256*hits m (gaps (all ts)) := by
  induction ts with
  | nil => simp [visit,need]
  | cons t ts ih =>
    obtain ⟨he,hl⟩ := ih (fun x hx => ht x (by simp [hx]))
    have hs := Tree.visit_time t hm
    have hv := Tree.visit_eq (ht t (by simp)) hm
    have ha : gaps (all (t::ts)) = gaps t.all ++ gaps (all ts) := by simp [gaps,all]
    rw [ha,hits_append,List.length_cons]
    simp only [visit,he,hv]
    exact ⟨rfl,by omega⟩

theorem traversal {ts : List (Tree α)} (ht : ∀ t ∈ ts, t.nested) {k K U h p r : Nat}
    (hk : 0 < k) (hh : 0 < h) (hp : 0 < p) (hl : p ≤ h^r) (hu : h^r ≤ 2^r*p)
    (hU : ∀ g ∈ all ts, -(U : Int) ≤ g.lo ∧ g.hi ≤ U)
    (hK : constant k ^ (2^k) * U ≤ K^k) :
    let m := iterate (potential (all ts)) h r
    p ≤ m ∧ m ≤ 4^r*p ∧ (visit m ts).out = need m ts ∧
    p * (visit m ts).time ≤ p*(8+160*ts.length) + 256*(K^r*volume (all ts)) := by
  obtain ⟨hm,hb,he⟩ := select_bound hk hh hl hu hU hK
  obtain ⟨hs,hc⟩ := visit_spec ht (Nat.lt_of_lt_of_le hp hm)
  refine ⟨hm,hb,hs,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _ hc)
  rw [Nat.mul_add p (8+_),Nat.mul_left_comm p 256]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _

end RangeMode.Run.Forest
