module

public import Diameter.RimStrip

@[expose] public section

/-!
# Numbering only occupied bins of a nondecreasing key
-/

namespace Diameter.Cuts

open Planar.QCircuit Cycles

variable {b m k l : Nat} {g : Fin b → Nat}

def Mono (g : Fin b → Nat) := ∀ x y, x.val ≤ y.val → g x ≤ g y

def firstOf (g : Fin b → Nat) (x : Fin b) : Bool :=
  decide (x.val = 0 ∨ g ⟨x.val-1,by omega⟩ < g x)

structure Occupied (c : Cuts b m) (g : Fin b → Nat) : Prop where
  ordered : Mono g
  starts : ∀ x, firstOf g x ↔ ∃ i, c.lo i = x

structure Split (b : Nat) where
  m : Nat
  c : Cuts b m
  d : Table c

def split (g : Fin b → Nat) (pos : 0 < b) (cap : b < 2^k) : Meter (Split b) :=
  let r := Enumeration.filtered (Index.fin b) (firstOf g)
    (P:=fun x => firstOf g x) (fun _ => Iff.rfl) (Nat.le_of_lt cap)
  let lo := fun i => (r.out.ix.val i).val
  have inc : ∀ i j : Fin r.out.n, i.val < j.val → (lo i).val < (lo j).val := by
    intro i j lt
    have h : r.out.ix.list.Pairwise
        (fun x y => code (Index.fin b) x.val < code (Index.fin b) y.val) :=
      Enumeration.ordered (Index.fin b) (firstOf g) (P:=fun x => firstOf g x)
        (fun _ => Iff.rfl) (Nat.le_of_lt cap)
    have a := List.pairwise_iff_getElem.mp h i.val j.val
      (by rw [r.out.ix.length];exact i.isLt) (by rw [r.out.ix.length];exact j.isLt) lt
    simp only [Index.list,List.getElem_ofFn] at a
    exact a
  let x : {x // firstOf g x} := ⟨⟨0,pos⟩,by simp [firstOf]⟩
  have hit : (lo (r.out.ix.key x)).val = 0 := by unfold lo;rw [r.out.ix.left]
  have nz : 0 < r.out.n := Nat.lt_of_le_of_lt (Nat.zero_le _) (r.out.ix.key x).isLt
  have beginAt : (lo ⟨0,nz⟩).val = 0 := by
    have e : r.out.ix.key x = ⟨0,nz⟩ := by
      apply Fin.ext
      apply Nat.eq_zero_of_not_pos
      intro h
      have := inc ⟨0,nz⟩ _ h
      omega
    rwa [e] at hit
  let c : Cuts b r.out.n := ⟨nz,lo,beginAt,inc⟩
  let z := c.store (k:=k) (Nat.lt_of_le_of_lt c.size cap)
  ⟨⟨_,c,z.out⟩,r.work+z.work+6*b+8⟩

def splitFee (b k : Nat) := Enumeration.fee b k+fee b k+6*b+8

theorem split_spec (q : Mono g) (pos : 0 < b) (cap : b < 2^k) :
    let z := split g pos cap
    Occupied z.out.c g ∧ z.work ≤ splitFee b k := by
  let r := Enumeration.filtered (Index.fin b) (firstOf g)
    (P:=fun x => firstOf g x) (fun _ => Iff.rfl) (Nat.le_of_lt cap)
  let c := (split g pos cap).out.c
  refine ⟨⟨q,?_⟩,Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Enumeration.filtered_cost (Index.fin b) (firstOf g) (P:=fun x => firstOf g x)
      (fun _ => Iff.rfl) (Nat.le_of_lt cap))
    (c.cost (k:=k) (Nat.lt_of_le_of_lt c.size cap))) _) _⟩
  intro x
  constructor
  · intro h
    exact ⟨r.out.ix.key ⟨x,h⟩,congrArg Subtype.val (r.out.ix.left ⟨x,h⟩)⟩
  rintro ⟨i,rfl⟩
  exact (r.out.ix.val i).property

namespace Occupied

variable {c : Cuts b m} (q : Occupied c g)
include q

theorem apart (i j : Fin m) (lt : i.val < j.val) : g (c.lo i) < g (c.lo j) := by
  have h := c.inc i j lt
  have a := (q.starts (c.lo j)).mpr ⟨j,rfl⟩
  rw [firstOf,decide_eq_true_eq] at a
  exact Nat.lt_of_le_of_lt (q.ordered (c.lo i) _ (show (c.lo i).val ≤ (c.lo j).val-1 by omega))
    (a.resolve_left (by omega))

theorem flat {x : Fin b} {i : Fin m} (a : c.Has x i) : g x = g (c.lo i) := by
  suffices ∀ t, ∀ h : t < b, c.Has ⟨t,h⟩ i → g ⟨t,h⟩ = g (c.lo i) from this _ x.isLt a
  intro t
  induction t with
  | zero =>
    intro h p
    have e : (⟨0,h⟩ : Fin b) = c.lo i := Fin.ext (Nat.eq_zero_of_le_zero p.1).symm
    rw [e]
  | succ t ih =>
    intro h p
    have l : (c.lo i).val ≤ t+1 := p.1
    rcases Nat.eq_or_lt_of_le l with e|lt
    · rw [show (⟨t+1,h⟩ : Fin b) = c.lo i from Fin.ext e.symm]
    have h0 : t < b := by omega
    have a0 : c.Has ⟨t,h0⟩ i := ⟨Nat.le_of_lt_succ lt,Nat.lt_trans (Nat.lt_succ_self _) p.2⟩
    rw [←ih h0 a0]
    apply Nat.le_antisymm _ (q.ordered _ _ (Nat.le_succ _))
    apply Nat.le_of_not_gt
    intro jump
    have first : firstOf g ⟨t+1,h⟩ := decide_eq_true (Or.inr jump)
    obtain ⟨j,e⟩ := (q.starts _).mp first
    have : j = i := c.single (e ▸ c.has_lo j) p
    subst j
    exact (Nat.ne_of_lt lt) (congrArg Fin.val e)

theorem iff {x : Fin b} {i : Fin m} : c.Has x i ↔ g x = g (c.lo i) := by
  refine ⟨fun h => q.flat h,?_⟩
  intro e
  have t := c.locate_spec x (depth_lt m)
  let j := (c.locate x).out
  have same : g (c.lo i) = g (c.lo j) := e.symm.trans (q.flat t.1)
  have ij : i = j := by
    apply Fin.ext
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.ne_of_lt (q.apart j i h) same.symm)
    exact Nat.le_of_not_gt (fun h => Nat.ne_of_lt (q.apart i j h) same)
  rw [ij]; exact t.1

theorem count (bound : ∀ x, g x < l) : m ≤ l := by
  let a : Fin m → Fin l := fun i => ⟨g (c.lo i),bound _⟩
  have z := (Index.fin m).image_bound (Index.fin l) (P:=fun _ => True) (Q:=fun _ => True)
    a (fun _ _ => trivial) (by
      intro i j e
      have same : g (c.lo i) = g (c.lo j) := congrArg Fin.val e
      exact c.single ((q.iff).mpr same) (c.has_lo i) |>.symm)
  rwa [Index.everything,Index.everything] at z

end Occupied
end Diameter.Cuts
