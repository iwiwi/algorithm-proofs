module

public import RangeMode.RunGap

@[expose] public section

namespace RangeMode.Run

def gaps (gs : List Interval) := gs.flatMap Interval.ds
def zeros (gs : List Interval) := (gs.map Interval.zero).sum
def volume (gs : List Interval) := (gs.map Interval.len).sum

/-- The zero argument is never evaluated by the modulus search.
The branch makes the shift identity total. -/
def potential (gs : List Interval) (m : Nat) :=
  if m = 0 then zeros gs else (gs.map (fun g => g.floorCount m)).sum

theorem gaps_le (gs : List Interval) : (gaps gs).length ≤ volume gs := by
  induction gs with
  | nil => simp [gaps]
  | cons g gs ih =>
    dsimp [gaps,volume] at *
    rw [List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (Interval.length _ _) ih

theorem hits_append (m : Nat) (xs ys : List Nat) :
    hits m (xs++ys) = hits m xs + hits m ys := by
  induction xs with
  | nil => simp [hits]
  | cons d ds ih => simp [hits,ih,Nat.add_assoc]

theorem gaps_small {gs : List Interval} {U : Nat}
    (h : ∀ g ∈ gs, -(U : Int) ≤ g.lo ∧ g.hi ≤ U) :
    ∀ d ∈ gaps gs, 0 < d ∧ d ≤ U := by
  intro d hd
  obtain ⟨g,hg,hu⟩ := List.mem_flatMap.mp hd
  obtain ⟨x,hx,he,hz,rfl⟩ := (Interval.member _ _ _).mp hu
  obtain ⟨ha,hb⟩ := h g hg
  unfold Interval.hi at hb; omega

theorem potential_eq (gs : List Interval) (m : Nat) :
    potential gs m = hits m (gaps gs) + zeros gs := by
  induction gs with
  | nil => simp [potential,gaps,zeros,hits]
  | cons g gs ih =>
    by_cases he : m = 0
    · subst m
      have hz : ∀ ds : List Nat, (∀ d ∈ ds, 0 < d) → hits 0 ds = 0 := by
        intro ds
        induction ds with
        | nil => simp [hits]
        | cons d ds ih =>
          intro hh
          have := hh d (by simp)
          simp [hits,Probe.bit,Nat.ne_of_gt this,ih (fun x hx => hh x (by simp [hx]))]
      have ht : ∀ d ∈ gaps (g::gs), 0 < d := by
        intro d hd
        obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hd
        obtain ⟨x,_,_,hx,rfl⟩ := (Interval.member _ _ _).mp hv
        omega
      rw [hz _ ht,potential,ite_eq_left rfl,Nat.zero_add]
    · have hp : 0 < m := Nat.pos_of_ne_zero he
      simp only [potential,ite_eq_right he,gaps,List.flatMap_cons,hits_append,zeros,List.map_cons,
        List.sum_cons,Interval.score g hp] at *
      omega

/-- Simultaneous deterministic guarantee for all the interval
occurrences in one correction pass, including multiplicities. -/
theorem select_bound {gs : List Interval} {k K U h p r : Nat}
    (hk : 0 < k) (hh : 0 < h) (hl : p ≤ h^r) (hu : h^r ≤ 2^r*p)
    (hU : ∀ g ∈ gs, -(U : Int) ≤ g.lo ∧ g.hi ≤ U)
    (hK : constant k ^ (2^k) * U ≤ K^k) :
    let m := iterate (potential gs) h r
    p ≤ m ∧ m ≤ 4^r*p ∧ p*hits m (gaps gs) ≤ K^r*volume gs := by
  have hd := gaps_small hU
  have he := selected_modulus hk hh
    (fun d hd' => ⟨(hd d hd').1,
      Nat.le_trans (Nat.mul_le_mul_left _ (hd d hd').2) hK⟩) (potential_eq gs) hl hu
  exact ⟨he.1,he.2.1,Nat.le_trans he.2.2 (Nat.mul_le_mul_left _ (gaps_le gs))⟩

end RangeMode.Run
