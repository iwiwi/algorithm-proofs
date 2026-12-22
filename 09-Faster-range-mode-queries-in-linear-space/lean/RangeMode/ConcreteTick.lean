module

public import RangeMode.ConcretePositions
public import RangeMode.ConcreteTests

@[expose] public section

namespace RangeMode.Concrete
open RAM Machine Machine.Cmd Fringe

def rising := set 13 (R 13 + K 1)

def matched := cond (W (R 14)) (R 16)
  (cond (R 16) (W (R 14)) rising skip) skip

def bigger := cond (R 16) (R 14) (backward rising skip) skip

def quantity (A : List Nat) (row : Bool) (q t : Nat) :=
  if row then peak A q t else (A.take t).count q

def tick (row : Bool) := cond (R 0) (R 14) skip (if row then bigger else matched)

def Change (n : Nat) (c : Cmd) (r m : Tape) (z cost : Nat) :=
  ∃ u, Keep 13 r u ∧ u 13 = z ∧ u 14 = r 14 ∧ u 16 = r 16 ∧ Exec (cap n) c r m u m cost

theorem up {n : Nat} {r m : Tape} (hn : 0 < n) (hc : r 13 ≤ n) :
    Change n rising r m (r 13 + 1) 1 :=
  ⟨put r 13 (r 13+1),(Keep.self _ _).edit _ _,by simp [put],rfl,rfl,
    assign (by unfold cap; msimp <;> omega)⟩

theorem matched_spec {A : List Nat} {r m : Tape} (hm : Positions.Correct A (occ A.length m))
    {q t} (ht : t < A.length) (h14 : r 14 = t) (h16 : r 16 = q)
    (h13 : r 13 = (A.take t).count q) :
    Change A.length matched r m ((A.take (t+1)).count q) 3 := by
  have he : m t = Positions.key A t := hm.item _ ht
  have hc := (List.take_sublist t A).count_le q
  have hd : A.count q ≤ A.length := List.count_le_length
  rw [Positions.step ht]
  unfold Change matched
  split
  · rename_i hx
    obtain ⟨u,ku,hu,hv,hw,eu⟩ := up (m := m) (r := r) (Nat.lt_of_le_of_lt (Nat.zero_le _) ht)
      (by omega)
    refine ⟨u,ku,by omega,hv,hw,takeYes ?_ (takeYes ?_ eu)⟩
    all_goals unfold cap; msimp <;> omega
  · rename_i hx
    refine ⟨r,Keep.self _ _,h13,rfl,rfl,?_⟩
    rcases Nat.lt_or_gt_of_ne hx with h | h
    · refine (takeYes ?_ (takeNo ?_ .skip)).le (by decide)
      all_goals unfold cap; msimp <;> omega
    · refine (takeNo ?_ .skip).le (by decide)
      unfold cap; msimp <;> omega

end RangeMode.Concrete
