module
public import Reach.RailCrossing

@[expose] public section

/-! A level uses one reserve allowance even when many light clusters are opened. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

def redRows (S : Foil.Sheet) (T : Foil.Tags) := S.filter (flagged T)

theorem red_group (S T k i) :
    reserve S T k i = groupOf (redRows S T) (here S T k) i := by
  simp only [reserve,redRows,localRows,group_filter,List.filter_reverse,List.filter_filter]
  simp [Bool.and_comm]

theorem mass_sum (g : Foil.Table p r u v j S) (nd : S.Nodup) {R : Nat}
    (pl : Foil.Planted p L u T R S.length) (k : Nat) {A : List Nat} (q : A.Nodup) :
    R * (A.map (mass S T k)).sum ≤ 2*S.length := by
  have b := widths_total (assign (here S T k) (redRows S T)) q
  simp only [assign,List.length_map] at b
  have h : mass S T k = widths (assign (here S T k) (redRows S T)) :=
    funext fun i => congrArg List.length (red_group S T k i)
  rw [h]
  exact Nat.le_trans (Nat.mul_le_mul_left R b)
    (marked_charge g R pl (nd.filter _) (fun _ e => List.mem_filter.mp e))

def available (S : Foil.Sheet) (R : Nat) := 2*S.length / R

theorem mass_sum_div (g : Foil.Table p r u v j S) (nd : S.Nodup) {R : Nat}
    (pl : Foil.Planted p L u T R S.length) (h : 0 < R) (k : Nat)
    {A : List Nat} (q : A.Nodup) :
    (A.map (mass S T k)).sum ≤ available S R :=
  (Nat.le_div_iff_mul_le h).mpr (by rw [Nat.mul_comm]; exact mass_sum g nd pl k q)

def present (S T k i) := i ∈ nodes S (here S T k)
def volume (S T k i) := (localRows S T k i).length
def border (S T k i) := (fringe S T k i).length

theorem vol_total (S T k) :
    tally (volume S T k) (nodes S (here S T k)) ≤ 2*S.length :=
  Nat.le_trans (widths_bill _) (by simp [assign])

theorem present_count (S T k) :
    (nodes S (here S T k)).length ≤ S.length :=
  Nat.le_trans (keys_size _) (by simp [assign])

theorem border_total {A : List Nat} (e : (A.map (mass S T k)).sum ≤ n)
    (h : ∀ i ∈ A, border S T k i ≤ mass S T k i + b) :
    tally (border S T k) A ≤ n + A.length*(b+1) := by
  suffices tally (border S T k) A ≤ (A.map (mass S T k)).sum + A.length*(b+1) from
    Nat.le_trans this (Nat.add_le_add_right e _)
  clear e
  induction A with
  | nil => simp [tally_nil]
  | cons i l ih =>
    have := ih (by intro; intro; apply h; exact .tail _ ‹_›)
    have := h i (.head _)
    rw [tally_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

end Reach.Rails
