module

public import Convolution.Main

@[expose] public section
set_option autoImplicit false

/-!
## Reducing the bit lengths for an equality query

The list of residuals below is used only to prove bounds. Its multiplicities
account for every chart and both orientations. A call on small residues
computes the number divisible by the current modulus using two possible
carries, without materializing this list.
-/

namespace MSSC.Wide

def zeros (d : Int) : Int := if d = 0 then 1 else 0

def divides (L : Nat) (d : Int) : Int := if (L:Int) ∣ d then 1 else 0

theorem carry {L : Nat} (hp : 0 < L) (x y z : Int) :
    (if x%L + y%L = z%L then (1:Int) else 0) +
    (if x%L + y%L = z%L + L then 1 else 0) = divides L (x+y-z) := by
  have p : 0 < (L:Int) := by omega
  have hx := Int.emod_nonneg x (Int.ne_of_gt p)
  have hy := Int.emod_nonneg y (Int.ne_of_gt p)
  have hz := Int.emod_nonneg z (Int.ne_of_gt p)
  have uz := Int.emod_lt_of_pos z p
  have ux := Int.emod_lt_of_pos x p
  have uy := Int.emod_lt_of_pos y p
  simp only [divides,Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  rw [Int.add_emod x y]
  by_cases e : x%L + y%L < L
  · rw [Int.emod_eq_of_lt (by omega) e]
    split <;> split <;> omega
  · have t : (x%L + y%L)%L = x%L + y%L - L := by
      have h := Int.emod_eq_of_lt (show 0 ≤ x%L+y%L-L by omega) (show x%L+y%L-L < L by omega)
      rwa [Int.sub_emod_right] at h
    rw [t]
    split <;> split <;> split <;> omega

def residues (n L c : Nat) (f : Table) :=
  support (cube n) (fun a => f a % L + c)

def reduced (q : Query) (L c : Nat) : Query :=
  ⟨q.n,bits L+1,residues q.n L 0 q.X,residues q.n L 0 q.Y,residues q.n L c q.Z⟩

def off (q : Chart) (s : Mask) : List Int :=
  (q.domain q.plan.k).flatMap fun z =>
    if z.output = s then (cuts z.2 q.plan.x).map (q.residual z) else []

def errors (q : Chart) (s : Mask) := off q s ++ off q.exchange s

def row (q : Query) (s : Mask) : List Int :=
  q.ranks.flatMap fun w =>
    (q.profile w).masks.flatMap fun D => errors (q.chart (q.profile w) D) (pack D s)

def allRows (q : Query) := (cube q.n).flatMap (row q)

theorem off_bound {q : Chart} (h : q.bounded) {s d} (hd : d ∈ off q s) :
    d.natAbs ≤ 2^(q.b+2) := by
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hd
  split at hz
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    exact q.residual_le h z u
  · contradiction

theorem errors_bound {q : Chart} (h : q.bounded) {s d} (hd : d ∈ errors q s) :
    d.natAbs ≤ 2^(q.b+2) :=
  (List.mem_append.mp hd).elim (off_bound h) (off_bound h.exchange)

theorem all_bound {q : Query} (h : q.bounded) {d} (hd : d ∈ allRows q) :
    d.natAbs ≤ 2^(q.b+2) := by
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hd
  obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp hs
  obtain ⟨D,hD,he⟩ := List.mem_flatMap.mp hw
  exact errors_bound (h.chart (mem_layer.mp (Profile.valid_mask hD)).1) he

theorem off_exact (q : Chart) (s : Mask) :
    q.halfTable s = total (off q s) zeros := by
  rw [Chart.halfTable,scatter_apply,Chart.records,total_map,off,total_flatMap]
  apply total_congr
  intro z _
  dsimp only
  split
  · rw [total_map]
    simp only [Chart.count,zeros,Chart.residual,Int.sub_eq_zero]
  · rfl

theorem exact_hits {q : Query} {s : Mask} (hs : s ∈ cube q.n) :
    q.result s = total (row q s) zeros := by
  rw [Query.result_eq hs,row,total_flatMap]
  apply total_congr
  intro w _
  rw [total_flatMap]
  apply total_congr
  intro D _
  rw [Chart.values,off_exact,off_exact,errors,total_append]

theorem rearrange_mod {n L : Nat} {D : Mask} (hD : D.length = n)
    (f : Table) (z : Mask) :
    Query.rearrange n D (residues n L 0 f) z = Query.rearrange n D f z % L := by
  by_cases he : ∃ s ∈ cube n, pack D s = z
  · obtain ⟨s,hs,rfl⟩ := he
    rw [Query.packed_read _ hD (mem_cube.mp hs),Query.packed_read _ hD (mem_cube.mp hs)]
    simp [residues,support,hs]
  · have e (v : Table) : Query.rearrange n D v z = 0 := by
      rw [Query.rearrange,scatter_apply,total_map,total_vanish]
      intro s hs
      exact ite_eq_right (fun eq => he ⟨s,hs,eq⟩)
    rw [e,e,Int.zero_emod]

end MSSC.Wide
