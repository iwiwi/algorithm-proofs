module

public import Diameter.SourceLeaves
public import Diameter.RotationTable

@[expose] public section

/-!
# Multiple-source shortest paths for a plane map

The input has positive, directed lengths on both orientations of
every edge. At marked leaves only the edge into the rest of the map
is needed. The order of the incidences used for ties can be unrelated
to their cyclic order in the embedding.
-/

namespace Diameter.Multiple

open Planar.QCircuit PathOrder Climb Cycles

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {w : D → Int} {order : D → Nat} {flag : V → Bool}
  {n h f m k : Nat} {L : A.Listing face m}

def size (h m k : Nat) := 2*m+h+k*(4*h)

def cost (n h m k : Nat) := (3*k+20)*h+(k+10)*n+10+(fee k+k)*size h m k

variable [DecidableEq D] [Inhabited V] [Inhabited D]

def solve (A : Layout V D) (vertices : Planar.QCircuit.Index V n)
    (darts : Planar.QCircuit.Index D h) (w : D → Int) (order : D → Nat)
    (flag : V → Bool) (m : Nat) (source : Nat → V) (k : Nat) :
    Meter (Index V D) :=
  let I := input A w flag vertices.list darts.list
  let u := Cycles.positions darts vertices A.vertex A.rot
  (assemble (code vertices) order (Cycles.order darts u.out) source k k 0 (m-1) I).add
    (u.work+5*h+4*n+5)

theorem solve_spec (S : A.Sphere face n h f) (P : Paths A w order)
    (leaf : Leaves A flag) (marked : ∀ i, i < m → flag (L.point i))
    (count : 0 < m) (room : h < 2^k) (cap : n ≤ 2^k) (height : m ≤ 2^k) :
    let z := solve A S.vertices S.darts w order flag m L.point k
    Right P L (input A w flag S.vertices.list S.darts.list) 0 (m-1) k k z.out ∧
    z.out.changes.length ≤ size h m k ∧ z.work ≤ cost n h m k := by
  obtain ⟨ω,w₀⟩ := positions_spec S.darts S.vertices S.stars (Nat.le_of_lt room) cap
  have interval := ready S P leaf marked count room
  let I := input A w flag S.vertices.list S.darts.list
  let ord := Cycles.order S.darts (positions S.darts S.vertices A.vertex A.rot).out
  obtain ⟨right,len,work⟩ := assemble_spec S (ord:=ord) ω (codes S.vertices cap) interval
    (b:=k) (by omega)
  have t := units_max S P L k 0 interval.top I
  have bound : units S P L k 0 (m-1) I ≤ size h m k :=
    Nat.le_trans t (Nat.add_le_add_right (Nat.add_le_add_left (initial_space S _ _) _) _)
  refine ⟨right,Nat.le_trans len bound,?_⟩
  have endCost := Nat.le_trans work (Nat.mul_le_mul_left _ bound)
  dsimp only [solve,Meter.add_work,cost,ord,positions] at w₀ endCost ⊢
  simp only [Nat.add_mul] at w₀ endCost ⊢
  omega

/-- Distances and interval records have their ordinary shortest
path meaning, independently of any reference tables. -/
theorem correct (S : A.Sphere face n h f) (pos : ∀ d, 0 < w d)
    (one : ∀ d e, order d = order e → d = e)
    (leaf : Leaves A flag) (marked : ∀ i, i < m → flag (L.point i))
    (count : 0 < m) (room : h < 2^k) (cap : n ≤ 2^k) (height : m ≤ 2^k) :
    let z := solve A S.vertices S.darts w order flag m L.point k
    z.work ≤ cost n h m k ∧ z.out.changes.length ≤ size h m k ∧
    ∃ P : Paths A w order, ∀ i, i < m →
      RowsMatch P (L.point i) (input A w flag S.vertices.list S.darts.list)
        (TimeLine.now i z.out.changes) ∧
      ∀ x, flag x = false →
        Shortest (network A w) (L.point i) x (z.out.query i x).out ∧
        (z.out.query i x).work ≤ queryFee k k := by
  classical
  have ex := optimal S.toValid (fun d => Int.le_of_lt (pos d))
  let δ := fun x y => (ex x y).choose
  have real : Realizes (network A w) δ := fun x y => (ex x y).choose_spec
  obtain ⟨P,_⟩ := paths_exist S.toValid pos one real
  obtain ⟨q,len,c⟩ := solve_spec S P leaf marked count room cap height
  refine ⟨c,len,P,fun i hi => ⟨q.parents i (by omega) (by omega),?_⟩⟩
  intro x u
  obtain ⟨eq,work⟩ := q.length i (by omega) (by omega) x ((listed S w flag x).mpr u)
  exact ⟨by rw [eq]; exact P.real _ _,work⟩

end Diameter.Multiple
