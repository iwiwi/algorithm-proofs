module

public import Diameter.Price.Raw
public import Diameter.Facial

@[expose] public section

/-!
# Signed local distance tables and their clique constraints
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

variable {X : Type} {n k : Nat} {I : Index X n} {H : Graph X} {x y : X} {c : Int}

structure Zone (X : Type) where
  points : List X
  ports : List X
  rims : List (List X)
  table : Trie Table

namespace Zone

variable {a b : Zone X} {z : Int} {r t l : Nat} {xs : List X}

def get (I : Index X n) (a : Zone X) (x y : X) :=
  let g := atVertex I a.table y
  (atVertex I g.out x).add (g.work+3)

def dist (I : Index X n) (a : Zone X) (x y : X) := (get I a x y).out

def offer (I : Index X n) (a : Zone X) (s : Table) (x y : X) : Meter Int :=
  let d := get I a x y
  let p := atVertex I s y
  ⟨d.out+p.out,d.work+p.work+3⟩

def getFee (k : Nat) := k+1+3+(k+1)
def bidFee (k : Nat) := getFee k+(k+1)+3

theorem get_cost (I : Index X n) (cap : n ≤ 2^k) (a : Zone X) (x y : X) :
    (get I a x y).work ≤ getFee k :=
  Nat.add_le_add (Nat.add_le_add_right (read_fee cap ..) _) (read_fee cap ..)

theorem bid_cost (I : Index X n) (cap : n ≤ 2^k) (a : Zone X) (s : Table) (x y : X) :
    (offer I a s x y).work ≤ bidFee k :=
  Nat.add_le_add_right (Nat.add_le_add (get_cost I cap ..) (read_fee cap ..)) _

def edge (I : Index X n) (a : Zone X) : Graph X :=
  fun x y c => x ∈ a.ports ∧ y ∈ a.ports ∧ dist I a x y = c

def OnFace (I : Index X n) (a : Zone X) (xs : List X) :=
  ∃ g : Nat → X, (∀ i, ∀ h : i < xs.length, xs[i] = g i) ∧
    ∀ u ∈ a.ports, ∀ v ∈ a.ports,
    Nonalternating (fun i => dist I a (g i) u - dist I a (g i) v) xs.length

structure Ordered (I : Index X n) (a : Zone X) : Prop where
  cover : ∀ x, x ∈ a.ports ↔ ∃ xs ∈ a.rims, x ∈ xs
  lists : ∀ xs ∈ a.rims, OnFace I a xs

structure Small (a : Zone X) (r t l : Nat) : Prop where
  points : a.points.length ≤ r
  ports : a.ports.length ≤ t
  rims : a.rims.length ≤ l
  each : ∀ xs ∈ a.rims, xs.length ≤ t

structure Valid (I : Index X n) (H : Graph X) (a : Zone X) : Prop where
  support : ∀ x ∈ a.ports, x ∈ a.points
  nonempty : a.ports ≠ []
  paths : ∀ x ∈ a.points, ∀ y ∈ a.ports, Walk H x y (dist I a x y)
  loop : ∀ x ∈ a.ports, dist I a x x ≤ 0

theorem Valid.real (p : Valid I H a) (q : edge I a x y c) : Walk H x y c :=
  q.2.2 ▸ p.paths _ (p.support _ q.1) _ q.2.1

def nearest (I : Index X n) (a : Zone X) (s : Table) (x : X) :=
  lowest (offer I a s x) a.ports

def extension (I : Index X n) (a : Zone X) (s : Table) (x : X) :=
  (nearest I a s x).out

theorem extension_spec (e : a.ports ≠ []) (I : Index X n) (s : Table) (x : X) (z : Int) :
    z ≤ extension I a s x ↔ ∀ y ∈ a.ports, z ≤ dist I a x y + price I s y :=
  lowest_spec _ _ e

theorem extension_le (ne : a.ports ≠ []) (I : Index X n) (s : Table) (x : X)
    (m : y ∈ a.ports) : extension I a s x ≤ dist I a x y + price I s y :=
  (extension_spec ne I s x _).mp (Int.le_refl _) _ m

theorem stands (p : Valid I H a) {s : Table} (f : Feasible (edge I a) (price I s))
    (m : x ∈ a.ports) : extension I a s x = price I s x := by
  have := extension_le p.nonempty I s x m
  have := p.loop _ m
  exact Int.le_antisymm (by omega) ((extension_spec p.nonempty ..).mpr
    (fun y h => f _ _ _ ⟨m,h,rfl⟩))

def write (I : Index X n) (s : Table) (a : Zone X) : Meter (Offers X) :=
  batch a.points fun x =>
    let e := nearest I a s x
    ⟨(x,e.out),e.work+2⟩

theorem written (I : Index X n) (s : Table) :
    (x,c) ∈ (write I s a).out ↔ x ∈ a.points ∧ extension I a s x = c := by
  simp [write,batch_mem,extension]; grind

def writeFee (k r t : Nat) := 1+(2+(1+(bidFee k+2)*t+2))*r+r

theorem write_cost (I : Index X n) (cap : n ≤ 2^k) (s : Table)
    (ne : a.ports ≠ []) (z : Small a r t l) :
    volume (write I s a) ≤ writeFee k r t := by
  have one (x : X) : (nearest I a s x).work ≤ 1+(bidFee k+2)*t :=
    Nat.le_trans (lowest_work (g:=offer I a s x) ne (fun _ _ => bid_cost I cap ..))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ z.ports) _)
  unfold volume write
  rw [batch_length]
  exact Nat.add_le_add (Nat.le_trans
    (batch_cost (fun x _ => Nat.add_le_add_right (one x) 2))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ z.points) _)) z.points

end Zone

end Diameter.Price
