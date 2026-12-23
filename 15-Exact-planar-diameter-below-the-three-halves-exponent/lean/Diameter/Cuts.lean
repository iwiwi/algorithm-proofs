module

public import Diameter.FanDiagram

@[expose] public section

/-!
# Compact consecutive blocks

The first entry of each nonempty block is stored. An inverse table
assigns a block number to every position in one shared scan.
-/

namespace Diameter

open Planar.QCircuit Fan

structure Cuts (b m : Nat) where
  pos : 0 < m
  lo : Fin m → Fin b
  zero : (lo ⟨0,pos⟩).val = 0
  inc : ∀ i j, i.val < j.val → (lo i).val < (lo j).val

namespace Cuts

variable {b m k : Nat} (c : Cuts b m)

include c in
theorem size : m ≤ b := by
  have inj (i j : Fin m) (e : c.lo i = c.lo j) : i = j := by
    apply Fin.ext
    by_cases lt : i.val < j.val
    · have := c.inc i j lt; omega
    by_cases gt : j.val < i.val
    · have := c.inc j i gt; omega
    omega
  have h := (Index.fin m).image_bound (Index.fin b) (P:=fun _ => True)
    (Q:=fun _ => True) c.lo (fun _ _ => trivial) inj
  rwa [Index.everything,Index.everything] at h

def stop (i : Fin m) := if h : i.val+1 < m then (c.lo ⟨i.val+1,h⟩).val else b

theorem range (i : Fin m) : (c.lo i).val < c.stop i ∧ c.stop i ≤ b := by
  unfold stop
  split
  · exact ⟨c.inc _ _ (Nat.lt_succ_self _),Nat.le_of_lt (Fin.isLt _)⟩
  exact ⟨Fin.isLt _,Nat.le_refl _⟩

def hi (i : Fin m) : Fin b :=
  ⟨c.stop i - 1,by have := c.range i;omega⟩

theorem last (i : Fin m) : (c.hi i).val+1 = c.stop i := by
  have := c.range i
  unfold hi
  dsimp only
  omega

theorem gap (i j : Fin m) (lt : i.val < j.val) : c.stop i ≤ (c.lo j).val := by
  have h : i.val+1 < m := by omega
  rw [stop,dite_eq_left h]
  by_cases eq : i.val+1 = j.val
  · exact Nat.le_of_eq (congrArg (fun j => (c.lo j).val) (Fin.ext eq))
  exact Nat.le_of_lt (c.inc _ _ (show i.val+1 < j.val by omega))

theorem next (i : Fin m) : c.lo (step i) = step (c.hi i) := by
  apply Fin.ext
  have eq := c.last i
  by_cases e : i.val+1 < m
  · have a : step i = ⟨i.val+1,e⟩ := Fin.ext (ite_eq_left e)
    rw [a]
    rw [stop,dite_eq_left e] at eq
    change _ = CycleRanks.roll b _
    rw [CycleRanks.roll,ite_eq_left (by omega),eq]
  have a : step i = ⟨0,c.pos⟩ := Fin.ext (ite_eq_right e)
  rw [a,c.zero]
  rw [stop,dite_eq_right e] at eq
  change _ = CycleRanks.roll b _
  rw [CycleRanks.roll,ite_eq_right (by omega)]

def Has (x : Fin b) (i : Fin m) := (c.lo i).val ≤ x.val ∧ x.val < c.stop i

theorem has_lo (i : Fin m) : c.Has (c.lo i) i := ⟨Nat.le_refl _,(c.range i).1⟩

theorem has_hi (i : Fin m) : c.Has (c.hi i) i := by
  have := c.last i
  have := c.range i
  unfold Has
  omega

theorem ordered {x y : Fin b} {i j : Fin m} (a : c.Has x i) (d : c.Has y j)
    (le : x.val ≤ y.val) : i.val ≤ j.val := by
  apply Nat.le_of_not_gt
  intro h
  have := c.gap j i (by omega)
  unfold Has at *
  omega

theorem single {x : Fin b} {i j : Fin m} (a : c.Has x i) (d : c.Has x j) : i = j :=
  Fin.ext (Nat.le_antisymm (c.ordered a d (Nat.le_refl _)) (c.ordered d a (Nat.le_refl _)))

def le (x : Fin b) (i : Nat) : Meter Bool :=
  ⟨decide ((c.lo (point c.pos i)).val ≤ x.val),4⟩

def locate (x : Fin b) : Meter (Fin m) :=
  let z := bisect (c.le x) 0 m
  ⟨point c.pos (z.out-1),z.work+3⟩

theorem point_eq (i : Nat) (h : i < m) :
    point c.pos i = ⟨i,h⟩ := Fin.ext (point_ok _ _ h)

theorem le_spec (x : Fin b) (i : Fin m) :
    (c.le x i.val).out = true ↔ (c.lo i).val ≤ x.val := by
  simp only [le,c.point_eq _ i.isLt,decide_eq_true_eq]

theorem locate_spec (x : Fin b) (lim : m < 2^k) :
    c.Has x (c.locate x).out ∧ (c.locate x).work ≤ 1+5*k+3 := by
  let pred := fun i => (c.le x i).out
  have p := lastPass_greatest (p:=pred) c.pos ((c.le_spec x ⟨0,c.pos⟩).mpr (by rw [c.zero];omega))
  change 0 < lastPass pred m at p
  have h := lastPass_le pred m
  generalize e : lastPass pred m = s at p h
  cases s with
  | zero => omega
  | succ j =>
    have u : j < m := by omega
    let i : Fin m := ⟨j,u⟩
    have a := (c.le_spec x i).mp (lastPass_pass (p:=pred) (k:=m) (j:=j) e)
    have iff (z : Nat) (hz : z < m) : pred z = true ↔ z < j+1 := by
      constructor
      · intro yes;have := lastPass_greatest (p:=pred) hz yes;omega
      intro l
      apply (c.le_spec x ⟨z,hz⟩).mpr
      by_cases eq : z = j
      · subst z; exact a
      exact Nat.le_trans (Nat.le_of_lt (c.inc _ i (show z < j by omega))) a
    obtain ⟨hit,cost⟩ := bisect_spec (p:=c.le x) (fee:=4) lim (Nat.zero_le (j+1))
      (by omega) (fun z _ endAt => ⟨iff z (by omega),Nat.le_refl _⟩)
    have bound : x.val < c.stop i := by
      unfold stop
      split
      next h =>
        have no := iff (j+1) h
        exact Nat.lt_of_not_ge fun l => Nat.lt_irrefl _ (no.mp ((c.le_spec x ⟨j+1,h⟩).mpr l))
      exact x.isLt
    refine ⟨?_,Nat.add_le_add_right cost _⟩
    unfold locate
    dsimp only
    rw [hit,Nat.add_sub_cancel,c.point_eq j u]
    exact ⟨a,bound⟩

structure Table (c : Cuts b m) where
  owner : Fin b → Fin m
  has : ∀ x, c.Has x (owner x)

def store (lim : m < 2^k) : Meter (Table c) :=
  letI : Inhabited (Fin m) := ⟨⟨0,c.pos⟩⟩
  let a := Slots.store (Index.fin b) c.locate
  ⟨⟨Slots.atKey (Index.fin b) a.out,by
    intro x;unfold a;rw [Slots.load];exact (c.locate_spec x lim).1⟩,a.work+2⟩

def fee (b k : Nat) := 2+(1+5*k+3+4)*b+2

theorem cost (lim : m < 2^k) : (c.store lim).work ≤ fee b k :=
  Nat.add_le_add_right (Slots.cost _ (fun x => (c.locate_spec x lim).2)) _

end Cuts
end Diameter
