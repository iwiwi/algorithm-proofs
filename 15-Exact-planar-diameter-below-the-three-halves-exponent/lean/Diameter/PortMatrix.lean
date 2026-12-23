module

public import Diameter.TerminalRows

@[expose] public section

/-!
# From local tables to all terminal rows of one hole

The source numbering is independent of the order of the goals.
The cache across the whole list includes repeated requests.
-/

syntax "extend_count" : tactic
macro_rules
  | `(tactic| extend_count) =>
  `(tactic| first
    | with_reducible exact Nat.le_refl _
    | with_reducible assumption
    | (with_reducible apply Nat.add_le_add <;> extend_count)
    | (with_reducible apply Nat.mul_le_mul <;> extend_count)
    | (with_reducible apply Nat.pow_le_pow_left <;> extend_count))

namespace Diameter.Tiny

open Planar.QCircuit Meter Search SeedArray

variable {V : Type} [Inhabited V] {G : Graph V} {z t R n k b v H : Nat} {xs : List (Data V)}
  {δ : V → V → Int} {goal : Nat → V}

def columns (label : V → Nat) (n k H : Nat) (xs : List (Data V))
    (goal : Nat → V) (b : Nat) : Meter (V → Nat → Int) :=
  let a := blocks label xs
  let requests := (List.range b).map (request label goal)
  let t := solveAll a.out n k ((H : Int)+1) requests
  (matrix label n t.out).add (a.work + t.work + 8*b + 4)

def columnPrice (z t R k N b : Nat) :=
  1+(blockFee z t+3)*N +
  fullBill (t*N) k k t (t*t) R 1 N (t*t*N) b +
  8*b+4+matrixCost (t*N) k b

def geometry (v N H t R k : Nat) :=
  v < 2^k ∧ N+v ≤ 2^k ∧ Memo.Room v k (Memo.maxEntries (t*t) t R) (H+1)

omit [Inhabited V] in
theorem geometry.smaller {N : Nat} (p : geometry v N H t R k) (s : n ≤ v) :
    geometry n N H t R k := by
  refine ⟨Nat.lt_of_le_of_lt s p.1, Nat.le_trans (Nat.add_le_add_left s _) p.2.1,p.2.2.1,
    Nat.lt_of_le_of_lt ?_ p.2.2.2⟩
  unfold maxTuple
  exact pair_le (pair_le (Nat.add_le_add_left s _) (Nat.add_le_add_left s _)) (Nat.le_refl _)

omit [Inhabited V] in
theorem prices_grow {N m : Nat} (le : n ≤ t*N) (ce : m ≤ t*t*N) :
    fullBill n k k t (t*t) R 1 N m b ≤ fullBill (t*N) k k t (t*t) R 1 N (t*t*N) b ∧
    matrixCost n k b ≤ matrixCost (t*N) k b := by
  unfold fullBill Incidence.budget buildFee singleFee perQuery matrixCost saveCost
  constructor <;> extend_count

variable (a : World G xs) (metric : Realizes G δ) (pict : PlanarImage δ)
  (bound : ∀ x y, (δ x y).natAbs ≤ H) (limited : ∀ d ∈ xs, d.Size z t R)
  (targets : ∀ i, i < b → terminal xs (goal i))

include metric pict bound limited targets

theorem columns_spec (q : Diameter.Quotient a.division n) (pos : ∀ x y c, G x y c → 0 ≤ c)
    (room : geometry n xs.length H t R k) (size : n ≤ t*xs.length) :
    let r := columns q.label n k H xs goal b
    (∀ x, terminal xs x → ∀ i, i < b → r.out x i = δ x (goal i)) ∧
      r.work ≤ columnPrice z t R k xs.length b := by
  let bs := blocks q.label xs
  let req := (List.range b).map (request q.label goal)
  have seeds : ∀ r ∈ req, Lists q (goal r.id) r.start := by
    intro r m
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
    exact requested q (targets i (List.mem_range.mp h))
  have one : ∀ r ∈ req, r.start.length ≤ 1 := by
    intro r m
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
    exact Nat.le_refl 1
  have fit : bs.out.size+n ≤ 2^k := by rw [show bs = _ from rfl,blocks_size];exact room.2.1
  obtain ⟨yes,c⟩ := solveAll_spec pict.reverse (a.metric metric).rev
    (fun x y => a.nonneg pos y x) (fun x y => bound y x) (common q pos limited) seeds one
    ((H : Int)+1) (by omega) room.1 fit room.2.2
  obtain ⟨hit,cost⟩ := matrix_spec yes room.1
  have u := array_work (xs:=xs) (fun d m => (block_cost q.label (limited d m)).1)
  obtain ⟨y,l⟩ := prices_grow (k:=k) (b:=b) (R:=R) size (arc_bound q.label limited)
  have sz : bs.out.size = xs.length := blocks_size _
  have len : req.length = b := by simp [req]
  rw [sz,len] at c
  exact ⟨hit,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add u (Nat.le_trans c y)) _) _) (Nat.le_trans cost l)⟩

def search (I : Index V v) (xs : List (Data V)) (cap : v ≤ 2^k) (H : Nat)
    (goal : Nat → V) (b : Nat) : Meter (V → Nat → Int) :=
  let r := ranks I xs cap
  (columns r.out.no r.out.n k H xs goal b).add (r.work+3)

def searchPrice (v z t R k N b : Nat) :=
  ranksCost v k t N+3+columnPrice z t R k N b

include a in
theorem search_spec (I : Index V v) (pos : ∀ x y c, G x y c → 0 < c)
    (room : geometry v xs.length H t R k) (cap : v ≤ 2^k) :
    let r := search I xs cap H goal b
    (∀ x, terminal xs x → ∀ i, i < b → r.out x i = δ x (goal i)) ∧
      r.work ≤ searchPrice v z t R k xs.length b := by
  obtain ⟨ok,n,e,c⟩ := ranks_spec I cap (fun d m => (limited d m).ports)
  have z := columns_spec a metric pict bound limited targets (quotient a ok pos)
    (fun x y c h => Int.le_of_lt (pos x y c h)) (room.smaller n) e
  exact ⟨z.1,Nat.add_le_add (Nat.add_le_add_right c _) z.2⟩

end Diameter.Tiny
