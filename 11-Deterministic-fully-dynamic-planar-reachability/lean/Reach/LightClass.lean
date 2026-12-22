module
public import Reach.DistanceCost

@[expose] public section

/-! The RAM chooses among only the first min(R, number of faces plus one) residues. Processing many small components needs no per-component pass of length R. -/
namespace Reach.Remainder
open Alg Word
variable {I J X : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {Q W : List Nat} {T : Tree Nat} {m n R i j x y z : Nat}

def limit (R : Nat) (W : List Nat) := min R (W.length+1)

def entries (T : Tree Nat) (R : Nat) (W : List Nat) :=
  W.map fun x => (Distance.level T x % R,x)

def count (E : Wave.Arcs) (i : Nat) := ((group E).bucket i).length

def scores (E : Wave.Arcs) (n : Nat) :=
  (List.range n).map fun i => (count E i,i)

def light (E : Wave.Arcs) (n : Nat) := ((Radix.sort (scores E n)).headD (0,0)).2

def pick (T : Tree Nat) (R : Nat) (W : List Nat) := light (entries T R W) (limit R W)

theorem count_eq (E : Wave.Arcs) (i : Nat) :
    count E i = (E.filter fun z => decide (z.1=i)).length := by
  rw [count,bucket_group,List.length_reverse,outgoing,List.length_map]

theorem sum_eq (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).sum = Portal.total f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,ih,Portal.total]

theorem sum_le (E : Wave.Arcs) (n : Nat) : Portal.total (count E) n ≤ E.length := by
  induction E with
  | nil =>
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [Portal.total,show count [] n=0 by simp [count_eq],Nat.add_zero]; exact ih
  | cons z E ih =>
    have t (i) : count (z::E) i = if z.1=i then count E i +1 else count E i := by
      rw [count_eq,count_eq]; by_cases e : z.1=i <;> simp [e]
    rw [Portal.one_extra t,List.length_cons]; split <;> omega

theorem lightest (E : Wave.Arcs) (h : 0 < n) :
    light E n < n ∧ n * count E (light E n) ≤ E.length := by
  obtain ⟨i,a,m⟩ := Portal.pigeonhole (count E) h
  have mem : (count E i,i) ∈ Radix.sort (scores E n) :=
    Radix.sort_mem.mpr (List.mem_map.mpr ⟨i,List.mem_range.mpr a,rfl⟩)
  have t := Radix.sorted (scores E n)
  unfold light
  cases e : Radix.sort (scores E n) with
  | nil => rw [e] at mem; cases mem
  | cons y L =>
    rw [e] at mem t
    have p : y ∈ Radix.sort (scores E n) := by rw [e]; simp
    obtain ⟨j,b,rfl⟩ := List.mem_map.mp (Radix.sort_mem.mp p)
    have low : count E j ≤ count E i := by
      rcases List.mem_cons.mp mem with u|u
      · exact Nat.le_of_eq (congrArg Prod.fst u.symm)
      exact (List.pairwise_cons.mp t).1 _ u
    exact ⟨List.mem_range.mp b,Nat.le_trans (Nat.mul_le_mul_left _ low)
      (Nat.le_trans m (sum_le E n))⟩

theorem sparse (T : Tree Nat) (W : List Nat) (a : 0 < R) :
    pick T R W < R ∧ R * count (entries T R W) (pick T R W) ≤ W.length := by
  obtain ⟨l,h⟩ := lightest (entries T R W) (show 0 < limit R W by unfold limit; omega)
  have s : limit R W * count (entries T R W) (pick T R W) ≤ W.length := by
    simpa only [pick,entries,List.length_map] using h
  refine ⟨Nat.lt_of_lt_of_le l (Nat.min_le_left ..),?_⟩
  by_cases e : R ≤ W.length+1
  · rwa [limit,Nat.min_eq_left e] at s
  have g : count (entries T R W) (pick T R W) = 0 := by
    apply Classical.byContradiction
    intro p
    have := Nat.le_mul_of_pos_right (limit R W) (Nat.pos_of_ne_zero p)
    unfold limit at *; omega
  rw [g,Nat.mul_zero]; exact Nat.zero_le _

end Reach.Remainder
