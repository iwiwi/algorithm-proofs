module

public import Diameter.Occupied

@[expose] public section

namespace Diameter.Cuts

open Planar.QCircuit

variable {b l m n k s t : Nat} {c : Cuts b m} {d : Cuts b n}
  {p : Placement b l} {x y : Fin b} {i : Fin m} {j : Fin n}

theorem span (eq : x.val / s = y.val / s) (pos : 0 < s) : y.val-x.val < s := by
  have a := Nat.mod_add_div x.val s
  have b := Nat.mod_add_div y.val s
  rw [eq] at a
  have := Nat.mod_lt y.val pos
  omega

def bins (p : Placement b l) (s : Nat) (x : Fin b) := (p.put x).val / s

abbrev Aligned (p : Placement b l) (s : Nat) (c : Cuts b m) := Occupied c (bins p s)

theorem make (p : Placement b l) (s : Nat) (pos : 0 < b) (cap : b < 2^k) :
    let z := split (bins p s) pos cap
    Aligned p s z.out.c ∧ z.work ≤ splitFee b k :=
  split_spec (fun _ _ le => Nat.div_le_div_right (p.mono le)) pos cap

theorem count (a : Aligned p s c) : m ≤ l/s+1 :=
  a.count fun _ => Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (Fin.isLt _)))

theorem nearby (a : Aligned p s c) (pos : 0 < s) (u : c.Has x i) (v : c.Has y i) :
    (p.put y).val - (p.put x).val < s := span ((a.flat u).trans (a.flat v).symm) pos

theorem Placement.dist (p : Placement b l) (x y : Fin b) :
    y.val-x.val ≤ (p.put y).val-(p.put x).val := by
  suffices ∀ j, ∀ h : j < b, j-x.val ≤ (p.put ⟨j,h⟩).val-(p.put x).val from this _ y.isLt
  intro j
  induction j with
  | zero => intro; omega
  | succ j ih =>
    intro h
    have k : j < b := by omega
    have z : (p.put ⟨j,k⟩).val < (p.put ⟨j+1,h⟩).val := p.inc _ _ (Nat.lt_succ_self _)
    have := ih k
    by_cases e : j < x.val
    · omega
    have t : (p.put x).val ≤ (p.put ⟨j,k⟩).val := p.mono (Nat.le_of_not_gt e)
    omega

theorem width (a : Aligned p s c) (pos : 0 < s) (i : Fin m) :
    c.stop i - (c.lo i).val ≤ s := by
  have := Nat.lt_of_le_of_lt (p.dist _ _) (nearby a pos (c.has_lo i) (c.has_hi i))
  have := c.last i
  omega

def refines (d : Cuts b n) (c : Cuts b m) :=
  ∀ x y i j, c.Has x i → d.Has x j → d.Has y j → c.Has y i

theorem nested (a : Aligned p (s*t) c) (z : Aligned p s d) : refines d c := by
  intro x y i j u l r
  apply a.iff.mpr
  apply Eq.trans _ (a.flat u)
  have eq := (z.flat r).trans (z.flat l).symm
  unfold bins at eq ⊢
  rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,eq]

theorem equal_owner (q : refines d c) (a : Table c) (z : Table d)
    (eq : z.owner x = z.owner y) : a.owner x = a.owner y :=
  (a.owns.mpr (q x y _ _ (a.has x) (z.has x) (z.owns.mp eq.symm))).symm

theorem inside {a : Table c} (q : refines d c) (j : Fin n) (x : Fin b) (l : d.Has x j) :
    a.owner x = a.owner (d.lo j) := a.owns.mpr (q _ _ _ _ (a.has _) (d.has_lo j) l)

theorem number (a : Aligned p (s*t) c) (z : Aligned p s d) (pos : 0 < t)
    (j k : Fin n) (u : c.Has (d.lo j) i) (v : c.Has (d.lo k) i) :
    k.val-j.val < t := by
  have h := (a.flat u).trans (a.flat v).symm
  unfold bins at h
  rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul] at h
  let f : Placement n (l/s+1) :=
    ⟨fun r => ⟨bins p s (d.lo r),Nat.lt_succ_of_le (Nat.div_le_div_right
       (Nat.le_of_lt (p.put _).isLt))⟩,z.apart⟩
  exact Nat.lt_of_le_of_lt (f.dist j k) (span (x:=f.put j) (y:=f.put k) h pos)

theorem many (a : Aligned p (s*t) c) (z : Aligned p s d) (pos : 0 < t)
    (xs : List (Fin n)) (nd : xs.Nodup) (w : ∀ j ∈ xs, c.Has (d.lo j) i) :
    xs.length ≤ t := by
  let f (j : Fin n) : Fin t := ⟨j.val%t,Nat.mod_lt _ pos⟩
  have eq (j k) (r : j ∈ xs) (q : k ∈ xs) (e : f j = f k) : j = k := by
    have same : j.val%t = k.val%t := congrArg Fin.val e
    have a1 := number a z pos j k (w _ r) (w _ q)
    have a2 := number a z pos k j (w _ q) (w _ r)
    have l := Nat.mod_add_div j.val t
    have u := Nat.mod_add_div k.val t
    by_cases d : j.val / t < k.val / t
    · have le := Nat.mul_le_mul_left t d
      rw [Nat.mul_succ] at le
      omega
    by_cases d : k.val / t < j.val / t
    · have le := Nat.mul_le_mul_left t d
      rw [Nat.mul_succ] at le
      omega
    have r : j.val/t = k.val/t := by omega
    rw [r] at l
    omega
  have nd' : (xs.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact (List.pairwise_iff_getElem.mpr (fun i j hi hj lt =>
      fun e => (Nat.ne_of_lt lt) (nd.getElem_inj.mp
       (eq _ _ (List.getElem_mem hi) (List.getElem_mem hj) e))))
  have b := le_subset (ys:=(Index.fin t).list) nd' (fun {_} _ => (Index.fin t).all _)
  rwa [List.length_map,Index.length] at b

end Diameter.Cuts
