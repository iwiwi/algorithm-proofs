module

public import Diameter.CompressBlock
public import Diameter.ZeroClasses

@[expose] public section

/-!
# All the global weight names on a hole

One sequence of backward searches serves all macroblocks. Materialize
only the compressed names for subsequent disk queries.
-/

namespace Diameter.Tiny

open Meter Planar.QCircuit Names

variable {V : Type} [Inhabited V] {δ : V → V → Int} {G : Graph V}
  {xs : List (Data V)} {b m B U H R t z v k w : Nat}
  {c : Cuts b m} {goal : Fin b → V}

def goalAt (goal : Fin b → V) (i : Nat) : V := if h : i < b then goal ⟨i,h⟩ else default

def globalNames (I : Index V v) (cap : v ≤ 2^k)
    (xs : List (Data V)) (c : Cuts b m) (goal : Fin b → V) (H U R : Nat) :
    Meter (Sheets V m) :=
  let y := ranks I xs cap
  let g := component y.out xs
  let a := columns g.out.2 g.out.1 k H xs (goalAt goal) b
  let r := Slots.store (Index.fin m) (fun i =>
    compressBlock I y.out xs (c.len i) U R (fun x j => a.out x (c.col i j).val))
  ⟨Slots.atKey (Index.fin m) r.out,y.work+g.work+a.work+r.work+5⟩

def globalPrice (v k N w z t R U B b m : Nat) :=
  ranksCost v k t N+componentFee z t N k+columnPrice z t R k N b+
  (2+(blockPrice v k N w z t R U B+4)*m)+5

theorem global_spec (I : Index V v) (cap : v ≤ 2^k)
    (A : World G xs) (metric : Realizes G δ) (pict : PlanarImage δ)
    (pos : ∀ x y c, G x y c → 0 ≤ c) (bound : ∀ x y, (δ x y).natAbs ≤ H)
    (small : ∀ d ∈ xs, d.Size z t R) (room : geometry v xs.length H t R k)
    (goals : ∀ i, terminal xs (goal i)) (wide : ∀ i, c.len i ≤ w)
    (lim : ∀ i, Counts (row c (fun x j => δ x (goal j)) i) (c.len i) B)
    (width : ∀ i x j, j < c.len i →
        (δ x (goal (c.col i j))-δ x (goal (c.col i 0))).natAbs ≤ U) :
    let r := globalNames I cap xs c goal H U R
    Full c (fun x i => δ x (goal i)) B r.out ∧ r.work ≤ globalPrice v k xs.length w z t R U B b m := by
  let y := (ranks I xs cap).out
  obtain ⟨rank,n,num,cost⟩ := ranks_spec I cap (fun d h => (small d h).ports)
  have targets (i) (h : i < b) : terminal xs (goalAt goal i) := by
    rw [goalAt,dite_eq_left h];exact goals _
  have cap' : y.n ≤ 2^k := Nat.le_trans n cap
  let g := component y xs
  have sz : g.out.1 ≤ y.n := component_count cap'
  have cc := component_cost small num cap'
  let a := columns g.out.2 g.out.1 k H xs (goalAt goal) b
  obtain ⟨hit,u⟩ := columns_spec A metric pict bound small targets (classes A rank pos cap')
    pos (room.smaller (Nat.le_trans sz n)) (Nat.le_trans sz num)
  have covered (i : Fin m) (x) (h : terminal xs x) (j : Nat) (_ : j < c.len i) :
      a.out x (c.col i j).val = δ x (goal (c.col i j)) := by
    refine Eq.trans (hit _ h _ (c.col i j).isLt) ?_
    rw [goalAt,dite_eq_left (c.col i j).isLt]
  have deal (i : Fin m) := compressBlock_spec I room.1 A metric pict small rank n num
    (site:=fun j => goal (c.col i j)) (fun _ _ => goals _)
    (c.pos_len i) (wide i) (lim i) (width i) (covered i)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    unfold globalNames;dsimp only;rw [Slots.load]
    exact (deal _).1
  · intro i
    unfold globalNames;dsimp only;rw [Slots.load]
    exact (deal _).2.1
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cost cc) u)
    (Slots.cost _ (fun i => (deal i).2.2))) _

end Diameter.Tiny
