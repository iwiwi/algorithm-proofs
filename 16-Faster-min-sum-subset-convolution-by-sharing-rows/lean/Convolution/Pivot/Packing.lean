module

public import Convolution.Pivot.Remainder

@[expose] public section
set_option autoImplicit false

/-! A pigeonhole argument bounds the number of halvings. The tuples
used to count possible vectors are never part of the program. -/

namespace MSSC.Pivot

def rounds (m : Nat) := (2*m+5)*(m+1)
def alphabet (m : Nat) := (List.range (2 * limit m + 1)).map fun i : Nat => (i:Int) - limit m
def row (m : Nat) (v : Vec) := (List.range m).map v

theorem ticket (m : Nat) : (draws (alphabet m) m).length < 2^rounds m := by
  rw [length_draws,alphabet,List.length_map,List.length_range,rounds,Nat.pow_mul]
  have h : 2 * limit m + 1 ≤ 2^(2*m+5) := by
    rw [limit,Nat.pow_add]
    have := Nat.two_pow_pos (2*m)
    omega
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left h _) (Nat.pow_lt_pow_right
    (Nat.one_lt_two_pow (by omega)) (Nat.lt_succ_self m))

theorem seat {m : Nat} {v : Vec} (h : bounded m (limit m) v) :
    row m v ∈ draws (alphabet m) m := by
  refine mem_draws.mpr ⟨by simp [row],?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have := h i (List.mem_range.mp hi)
  exact List.mem_map.mpr ⟨(v i + (limit m : Int)).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem vanish {m : Nat} {b : Basis} {v z x : Vec}
    (h : liftable m b v (2^rounds m) z)
    (hb : ∀ i < m, (v i).natAbs + price b i ≤ limit m)
    (hx : zeros m b x) :
    dot m v x = 0 := by
  rw [h.scale hx]
  obtain ⟨c,h⟩ := h
  let D := (2:Int)^rounds m
  have hd : 0 < D := Int.pow_pos (by decide)
  let vs (a : Nat) := rounded b c z D a
  let l := List.range (2^rounds m)
  let fs (a : Nat) := row m (vs a)
  have sub : l.map fs ⊆ draws (alphabet m) m := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    have he : (a:Int).natAbs ≤ D.natAbs := by
      simpa [D,Int.natAbs_pow] using Nat.le_of_lt (List.mem_range.mp ha)
    exact seat (fun i hi => Nat.le_trans (rounded_le (h i hi) hd he) (hb i hi))
  by_cases e : dot m z x = 0
  · rw [e,Int.mul_zero]
  exfalso
  have hn : (l.map fs).Nodup := by
    apply nodup_image List.nodup_range
    intro a _ d _ eq
    have p : dot m (vs a) x = dot m (vs d) x :=
      dot_congr (fun i hi => List.map_inj_left.mp eq i (List.mem_range.mpr hi)) x
    simp only [vs,rounded_value hx] at p
    have hz : ((a:Int)-d)*dot m z x = 0 := by rw [Int.sub_mul,p,Int.sub_self]
    have := (Int.mul_eq_zero.mp hz).resolve_right e
    omega
  have ht := Nat.not_le_of_gt (ticket m)
  apply ht
  simpa [l] using hn.length_le_of_subset sub

end MSSC.Pivot
