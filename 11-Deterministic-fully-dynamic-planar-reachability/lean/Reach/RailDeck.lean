module
public import Reach.KeyedWork

@[expose] public section

/-! Static metadata contains every numeric lookup needed to find heavy nodes and issue repairs. -/
namespace Reach.Rails
open Alg Bracket
noncomputable section
variable {S : Foil.Sheet} {T : Foil.Tags} {k i m n R h a b : Nat} {f : Flux.Signal Nat}

abbrev Stats := Foil.Sheet × Nat
abbrev Kit := Tree Nat × Tree Plan × Tree Stats × List Nat × List Nat

def counts (T : Foil.Tags) (N : Tree Nat) (C : Foil.Sheet) : Stats :=
  (rim N C,(C.filter (flagged T)).length)

def stats (S T k) := batch (assign (here S T k) S) (fun _ => counts T (here S T k))
def ids (S T k) := nodes S (here S T k)
def large (S T a k) := (ids S T k).filter fun i => decide (a+1 ≤ mass S T k i)
def kit (S : Foil.Sheet) (T : Foil.Tags) (a k : Nat) : Kit :=
  (here S T k,stage S T k,stats S T k,ids S T k,large S T a k)

def deck (S T a h) := keyed (List.range (h+1)) (kit S T a)

theorem stats_read (q : present S T k i) :
    (stats S T k).get i = some (fringe S T k i,mass S T k i) := batch_get _ q

theorem large_spec : i ∈ large S T a k ↔ present S T k i ∧ a < mass S T k i := by
  rw [large,List.mem_filter,decide_eq_true_eq]; rfl

theorem large_nd (S T a k) : (large S T a k).Nodup := (node_nd ..).filter _

theorem lower_sum {A : List Nat} {q : Nat → Nat} (z : ∀ i ∈ A, a ≤ q i) :
    a*A.length ≤ (A.map q).sum := by
  induction A with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (z _ (.head _)) (ih (fun _ m => z _ (.tail _ m)))

theorem Ready.large_le (q : Ready S T R) (a k) :
    (large S T a k).length ≤ available S R / (a+1) := by
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
  rw [Nat.mul_comm]
  exact Nat.le_trans (lower_sum (fun _ m => (large_spec.mp m).2))
    (q.charges _ (large_nd ..))

theorem deck_get (S T a) (l : k ≤ h) :
    (deck S T a h).get k = some (kit S T a k) :=
  key_read (List.mem_range.mpr (Nat.lt_succ_of_le l))

end
end Reach.Rails
