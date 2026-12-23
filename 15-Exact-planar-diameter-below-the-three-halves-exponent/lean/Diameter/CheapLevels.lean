module

public import Diameter.ColdLevels

@[expose] public section

namespace Diameter.Separator

open Planar.QCircuit Planar.Credit Cycles

variable {V D F : Type} {n h f k : Nat} {A : Layout V D} {face : D → F}
  {a : A.Tree} {level : V → Nat} {j l t : Nat}

def horizontal (g : Data V D F n h f) (level : V → Nat) : Meter (Nat → Nat) :=
  let d := Buckets.build g.darts (fun e => level (g.A.vertex e))
    (fun e => if level (g.A.End e) = level (g.A.vertex e) then 1 else 0) n
  ⟨fun j => if j < n then (Meter.read d.out j).out else 0,d.work+3⟩

theorem horizontal_spec (S : A.Sphere face n h f) (cap : Fits n h f k)
    (lev : ∀ x, level x = a.depth x) :
    let z := horizontal (data S) level
    (∀ j, z.out j = S.darts.count (Layout.Horizontal a j)) ∧ z.work ≤ Buckets.fee h n k+3 := by
  let w (e : D) := if level (A.End e) = level (A.vertex e) then 1 else 0
  have lim (d : D) : level (A.vertex d) < n := by rw [lev]; exact Trees.depth_bound _ S.vertices _
  obtain ⟨v,b⟩ := Buckets.build_spec S.darts lim w (k:=k) (by have := cap.primal; omega)
  refine ⟨fun j => ?_,Nat.add_le_add_right b _⟩
  change (if j < n then (Meter.read (Buckets.build S.darts (fun d => level (A.vertex d))
    w n).out j).out else 0) = _
  split
  next hj =>
    rw [v j hj,Index.count,Index.mass,Index.mass]
    apply total_congr
    intro d _
    by_cases e : a.depth (A.vertex d) = j
    · simp [w,lev,Layout.Horizontal,e]
    simp [lev,Layout.Horizontal,e]
  next hj =>
    symm
    apply S.darts.zero
    intro e g
    apply hj
    rw [←g.1]
    exact Trees.depth_bound a S.vertices _

def low (t l : Nat) (c : Nat → Nat) (j : Nat) :=
  decide (j ≤ l ∧ l < j+t ∧ c j ≤ t)

def high (t l : Nat) (c : Nat → Nat) (j : Nat) :=
  decide (l < j ∧ j ≤ l+t ∧ c j ≤ t)

def choosePair (n t l : Nat) (c : Nat → Nat) : Nat × Nat :=
  (((List.range (n+1)).find? (low t l c)).getD 0,
   ((List.range (n+1)).find? (high t l c)).getD 0)

theorem chosen {p : Nat → Bool} (ok : ∃ i, i ≤ n ∧ p i) :
    p (((List.range (n+1)).find? p).getD 0) := by
  obtain ⟨i,u,v⟩ := ok
  cases e : (List.range (n+1)).find? p
  · exact (List.find?_eq_none.mp e i (List.mem_range.mpr (Nat.lt_succ_of_le u)) v).elim
  exact List.find?_some e

def pair (g : Data V D F n h f) (level : V → Nat) (t l : Nat) : Meter (Nat × Nat) :=
  let c := horizontal g level
  ⟨choosePair n t l c.out,c.work+8*n+9⟩

def pairFee (n h k : Nat) := Buckets.fee h n k+3+8*n+9

structure Around (a : A.Tree) (I : Index D h) (t l lo hi : Nat) : Prop where
  before : lo ≤ l
  after : l < hi
  flat : I.count (Layout.Horizontal a lo) ≤ t
  upper : I.count (Layout.Horizontal a hi) ≤ t
  close : hi ≤ lo+2*t

theorem pair_spec (S : A.Sphere face n h f) (cap : Fits n h f k)
    (simple : A.Loopless) (lev : ∀ x, level x = a.depth x)
    (small : l < n) (pos : 0 < t) (size : h ≤ t*t) :
    let z := pair (data S) level t l
    Around a S.darts t l z.out.1 z.out.2 ∧ z.work ≤ pairFee n h k := by
  obtain ⟨v,b⟩ := horizontal_spec S cap lev
  let c := (horizontal (data S) level).out
  have a₁ : low t l c (choosePair n t l c).1 := by
    obtain ⟨i,u,h,s⟩ := Layout.cheap_before a simple S.darts l pos size
    exact chosen (n:=n) ⟨i,by omega,decide_eq_true ⟨u,h,by unfold c; rwa [v]⟩⟩
  have a₂ : high t l c (choosePair n t l c).2 := by
    obtain ⟨i,u,h,s⟩ := Layout.cheap_after a S.darts (l+1) pos size
    by_cases ok : i ≤ n
    · exact chosen (n:=n) ⟨i,ok,decide_eq_true ⟨by omega,by omega,by unfold c; rwa [v]⟩⟩
    have eq : c n = 0 := by
      change (if n < n then _ else 0) = (0 : Nat)
      rw [ite_eq_right (Nat.lt_irrefl n)]
    exact chosen (n:=n) ⟨n,Nat.le_refl _,decide_eq_true ⟨small,by omega,by omega⟩⟩
  have u := of_decide_eq_true a₁
  have d := of_decide_eq_true a₂
  refine ⟨⟨u.1,d.1,?_,?_,?_⟩,Nat.add_le_add_right (Nat.add_le_add_right b _) _⟩
  · exact (v _).symm ▸ u.2.2
  · exact (v _).symm ▸ d.2.2
  change (choosePair n t l c).2 ≤ (choosePair n t l c).1+2*t
  omega

end Diameter.Separator
