module

public import Diameter.Subanchor

@[expose] public section

/-!
# The budget for gaps, including long artificial stretches
-/

namespace Diameter.Cuts

open Window Planar.Credit

structure Gaps where
  short : List Nat
  long : List Nat
  near : List Nat

variable {b m n l s M T : Nat} {c : Cuts b m} {d : Cuts b n}
  {p : Placement b l} (i : Fin m)

def atRank (c : Cuts b m) (i : Fin m) (p : Placement b l) (z : Nat) :=
  (p.put (c.col i z)).val

def distance (c : Cuts b m) (i : Fin m) (p : Placement b l) (z : Nat) :=
  c.atRank i p (z+1) - c.atRank i p z

def gaps (c : Cuts b m) (i : Fin m) (p : Placement b l) (M s : Nat) : Meter Gaps :=
  let xs := List.range (c.lastIndex i)
  let f z := decide (c.distance i p z ≤ M)
  ⟨⟨xs.filter f,xs.filter (!f ·),xs.filter (fun z => decide (c.distance i p z ≤ s))⟩,8+40*c.len i⟩

theorem short_mem {z : Nat} :
    z ∈ (c.gaps i p M s).out.short ↔ z < c.lastIndex i ∧ c.distance i p z ≤ M := by
  simp [gaps]

theorem long_mem {z : Nat} :
    z ∈ (c.gaps i p M s).out.long ↔ z < c.lastIndex i ∧ M < c.distance i p z := by
  simp [gaps]

theorem near_mem {z : Nat} :
    z ∈ (c.gaps i p M s).out.near ↔ z < c.lastIndex i ∧ c.distance i p z ≤ s := by
  simp [gaps]

theorem long_charge (f : Nat → Nat) (xs : List Nat) :
    (xs.filter (fun z => !decide (f z ≤ M))).length*M ≤ total f xs := by
  induction xs with
  | nil => simp [total]
  | cons z xs ih =>
    rw [total,List.filter_cons]
    split
    next h =>
      simp at h
      rw [List.length_cons,Nat.succ_mul]
      omega
    omega

theorem long_span (c : Cuts b m) (i : Fin m) (p : Placement b l) (q : Nat)
    (e : q < c.len i) :
    total (c.distance i p) (List.range q) + c.atRank i p 0 = c.atRank i p q := by
  have add (xs : List Nat) (y : Nat) :
      total (c.distance i p) (xs++[y]) = total (c.distance i p) xs + c.distance i p y := by
    induction xs <;> simp [total, *,Nat.add_assoc]
  induction q with
  | zero => simp [total]
  | succ q ih =>
    have u : c.atRank i p q ≤ c.atRank i p (q+1) := by
      apply p.mono
      rw [col_num _ _ (by omega),col_num _ _ e]
      omega
    rw [List.range_succ,add,distance]
    have := ih (by omega)
    omega

structure Partitioned (a : Frame c d) (i : Fin m) (g : Gaps) (T M : Nat) : Prop where
  part : Partition (c.segment i) g.short g.long
  small : g.short.length ≤ T
  few : g.long.length ≤ T/M
  disjoint : ∀ j ∈ g.short, j ∉ g.long
  sub : g.near ⊆ g.short
  close : g.near.length ≤ T
  tiny : ∀ z, Tiny g.near (a.intervalAt i z)

variable (a : Frame c d)

theorem partitioned (big : Aligned p T c) (small : Aligned p s d)
    (tl : 0 < T) (sl : 0 < s) (cut : s ≤ M) :
    Partitioned a i (c.gaps i p M s).out T M where
  part := by
    constructor
    · intro z h
      rw [short_mem,long_mem]
      have : z < c.lastIndex i := h.2
      omega
    intro z h
    exact ⟨Nat.zero_le _,((short_mem i).mp h).1⟩
  small := by
    have e : c.len i ≤ T := width big tl _
    apply Nat.le_trans (List.length_filter_le ..)
    rw [List.length_range,lastIndex];omega
  few := by
    apply (Nat.le_div_iff_mul_le (Nat.lt_of_lt_of_le sl cut)).mpr
    apply Nat.le_trans (long_charge (c.distance i p) (List.range (c.lastIndex i)))
    have z := long_span c i p (c.lastIndex i) (by have := c.endIndex i;omega)
    have v := nearby big tl (c.col_mem i 0) (c.col_mem i (c.lastIndex i))
    unfold atRank at z;omega
  disjoint := by
    intro j h g
    exact Nat.not_lt_of_ge ((short_mem i).mp h).2 ((long_mem i).mp g).2
  sub := by
    intro j m
    obtain ⟨u,h⟩ := (near_mem i).mp m
    exact (short_mem i).mpr ⟨u,Nat.le_trans h cut⟩
  close := by
    have e : c.len i ≤ T := width big tl _
    apply Nat.le_trans (List.length_filter_le ..)
    rw [List.length_range,lastIndex];omega
  tiny := by
    intro z j h
    have e := a.fits i z
    obtain ⟨u,v⟩ := h
    have := c.endIndex i
    rw [near_mem]
    have x := (a.relative_mem i z (x:=j) (by omega)).mp ⟨u,by omega⟩
    have y := (a.relative_mem i z (x:=j+1) (by omega)).mp ⟨by omega,v⟩
    exact ⟨by omega,Nat.le_of_lt (nearby small sl x y)⟩

end Diameter.Cuts
