module

public import Diameter.Price.Reduced

@[expose] public section

/-!
# Restored signed columns and the table of all local ports
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

open Multiple Seeded

variable {X Y : Type} {G : Layout X Y} {n k : Nat} {I : Index X n}
  {u v : Patch G} {w : Y → Int} {x y : X} {c : Int}

section

variable {V Z : Type} [Inhabited Z] {xs : List V} {p m : Nat}

def mapped (I : Index X n) (g : V → X) (xs : List V) (f : V → Meter Z) :=
  let a := batch xs fun x =>
    let r := f x
    ⟨(g x,r.out),r.work+1⟩
  (putAll I a.out).add (a.work+2)

theorem at_mapped (I : Index X n) {g : V → X} (inj : ∀ v w, g v = g w → v = w)
    (f : V → Meter Z) {v : V} (m : v ∈ xs) :
    (atVertex I (mapped I g xs f).out (g v)).out = (f v).out := by
  let h (x) : Meter (X × Z) := ⟨(g x,(f x).out),(f x).work+1⟩
  have a := put_spec I (x:=g v) (xs:=(batch xs h).out)
    ⟨_,(batch_mem h).mpr ⟨_,m,rfl⟩⟩
  obtain ⟨z,_,e⟩ := (batch_mem _).mp a
  obtain ⟨b,c⟩ := Prod.mk.inj e
  obtain rfl := inj _ _ b
  exact c.symm

theorem mapped_cost (cap : n ≤ 2^k) (I : Index X n) (g : V → X) (f : V → Meter Z)
    (h : xs.length ≤ m) (cost : ∀ x ∈ xs, (f x).work ≤ p) :
    (mapped I g xs f).work ≤ keyFee k m p := by
  let a (x) : Meter (X × Z) := ⟨(g x,(f x).out),(f x).work+1⟩
  have c := put_work cap I (batch xs a).out
  rw [batch_length] at c
  have d := batch_cost (xs:=xs) (f:=a) (fun x m => Nat.add_le_add_right (cost x m) 1)
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.le_trans d (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)) _)
    (Nat.le_trans c (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _))

end

variable {s : Table} {r t l : Nat}

def column (I : Index X n) (k : Nat) (u : Patch G) (s : Table)
    (es : List (Edge u.p.V)) (y : u.p.V) :=
  let d := toward u.p.G.vertices es y k
  let b := atVertex I s (u.point y)
  let a := mapped I u.point u.p.G.vertices.list fun x =>
    let p := atVertex I s (u.point x)
    ⟨Seeded.read u.p.G.vertices d.out x+p.out-b.out,p.work+3⟩
  a.add (d.work+b.work+3+u.p.n)

def data (I : Index X n) (k : Nat) (w : Y → Int) (u : Patch G) (s : Table) :
    Meter (Zone X) :=
  let d := reduced I w u s
  let ps := ports u
  let fs := rims u
  let a := mapped I u.point ps (column I k u s d.out)
  ⟨⟨points u,ps.map u.point,fs.out,a.out⟩,d.work+fs.work+a.work+10*u.p.h+10⟩

def columnFee (k n h : Nat) :=
  Seeded.cost n h k+(k+1)+3+n+keyFee k n (k+1+3)

def dataFee (k n h t l : Nat) :=
  redFee k h+rimFee h l+keyFee k t (columnFee k n h)+10*h+10

theorem column_spec (I : Index X n) (f : Feasible (graph u w) (price I s))
    (cap : n ≤ 2^k) (room : u.p.n+u.p.h < 2^k) (y : u.p.V) :
    let a := column I k u s (reduced I w u s).out y
    (∀ x, Shortest (inner u w) x y (atVertex I a.out (u.point x)).out) ∧
    a.work ≤ columnFee k u.p.n u.p.h := by
  obtain ⟨p,c⟩ := available f room y
  constructor
  · intro x
    rw [column,add_out,at_mapped I u.sits.vertices _ (u.p.G.vertices.all x)]
    exact p x
  unfold column columnFee
  refine Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add c (read_fee cap ..)) _) _) ?_
  apply mapped_cost cap I _ _ (Nat.le_of_eq u.p.G.vertices.length)
  exact fun _ _ => Nat.add_le_add_right (read_fee cap ..) _

theorem data_cost (f : Feasible (graph u w) (price I s)) (cap : n ≤ 2^k)
    (room : u.p.n+u.p.h < 2^k) :
    (data I k w u s).work ≤ dataFee k u.p.n u.p.h (u.p.marks+1) u.p.holes := by
  refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (reduced_cost I cap ..) (rims_cost u)) ?_) _) _
  exact mapped_cost cap I _ _ (Nat.le_of_eq (ports_length u))
    (fun y _ => (column_spec I f cap room y).2)

theorem distance (f : Feasible (graph u w) (price I s)) (cap : n ≤ 2^k)
    (room : u.p.n+u.p.h < 2^k) (x : u.p.V) {y : u.p.V} (m : y ∈ ports u) :
    Shortest (inner u w) x y (Zone.dist I (data I k w u s).out (u.point x) (u.point y)) := by
  simp only [Zone.dist,Zone.get,data,add_out,at_mapped I u.sits.vertices _ m]
  exact (column_spec I f cap room y).1 x

theorem global_distance (f : Feasible (graph u w) (price I s)) (cap : n ≤ 2^k)
    (room : u.p.n+u.p.h < 2^k) (m : u.inside x) (v : y ∈ (ports u).map u.point) :
    Shortest (graph u w) x y (Zone.dist I (data I k w u s).out x y) := by
  obtain ⟨x,rfl⟩ := m
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp v
  exact (renumber_dist (path_iff u w)).mp (distance f cap room x m)

end Diameter.Price
