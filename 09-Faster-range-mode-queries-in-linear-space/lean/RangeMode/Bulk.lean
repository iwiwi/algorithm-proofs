module

public import RangeMode.ProductTree

@[expose] public section

/-! Combining the tree and both factor images. Space here is the
variable data body, excluding the input and a parameter header. -/
namespace RangeMode.Bulk
open Thin Rule

structure Product where
  m : Nat
  r : Nat
  c : Nat
  s : Nat
  h : Nat
  k : Nat
  z : Nat
  A : Index
  B : Index
  aTile : A.t = (left m).grouped h
  bTile : B.t = (right m).grouped h
  ak : A.k = k
  bk : B.k = k
  az : A.lanes = z
  bz : B.lanes = z

namespace Product

def depth (P : Product) := P.h*P.k
def n (P : Product) := rows P.m P.r P.depth
def w (P : Product) := cols P.m P.c P.depth
def d (P : Product) := 2^P.depth*P.z
def table (P : Product) := full P.m P.r P.c P.depth P.s
def body (P : Product) := P.A.space P.r + (P.B.space P.c + P.table)

def build (P : Product) (X Y : Matrix) :=
  append (P.A.space P.r) (P.A.build X)
    (append (P.B.space P.c) (P.B.build Y)
      (materialize P.m P.r P.c P.z P.depth P.s X Y))

theorem aDims (P : Product) :
    P.r*P.A.t.R^P.A.k = P.n ∧ P.A.lanes*P.A.t.D^P.A.k = P.d := by
  rw [P.aTile,P.ak,P.az]
  change P.r * (rowSize P.m ^ P.h)^P.k = P.r * rowSize P.m ^ (P.h*P.k) ∧
    P.z * (2^P.h)^P.k = 2^(P.h*P.k)*P.z
  rw [Nat.pow_mul,Nat.pow_mul 2,Nat.mul_comm P.z]
  exact ⟨rfl,rfl⟩

theorem bDims (P : Product) :
    P.c*P.B.t.R^P.B.k = P.w ∧ P.B.lanes*P.B.t.D^P.B.k = P.d := by
  rw [P.bTile,P.bk,P.bz]
  change P.c * (colSize P.m ^ P.h)^P.k = P.c * colSize P.m ^ (P.h*P.k) ∧
    P.z * (2^P.h)^P.k = 2^(P.h*P.k)*P.z
  rw [Nat.pow_mul,Nat.pow_mul 2,Nat.mul_comm P.z]
  exact ⟨rfl,rfl⟩

theorem aSpace (P : Product) :
    P.A.space P.r * P.A.g^P.A.s ≤ 2^P.k * (P.n*P.d) := by
  have e := P.A.space_bound P.r
  rw [Index.input,P.aDims.1,P.aDims.2,P.ak] at e
  exact e

theorem bSpace (P : Product) :
    P.B.space P.c * P.B.g^P.B.s ≤ 2^P.k * (P.w*P.d) := by
  have e := P.B.space_bound P.c
  rw [Index.input,P.bDims.1,P.bDims.2,P.bk] at e
  exact e

theorem prodSpace (P : Product) {x : Nat} (h : common P.m * x ≤ privateCount P.m) :
    P.table * x^P.s ≤ P.n*P.w * 2^P.depth := full_bound h _ _ _ _

def leafTime (P : Product) (a : Nat) := P.A.time a + P.B.time a + 24*(P.z+1)
def time (P : Product) (a : Nat) := (P.leafTime a + 140)*leaves P.depth P.s

def read (P : Product) (a : Nat) (X Y : Matrix) (mem : Mem) : Factors :=
  fun path i j =>
    let u := P.A.query a path X mem i
    let v := P.B.query a path Y (view mem (P.A.space P.r)) j
    ⟨dot P.z u.val v.val, u.time + v.time + 24*(P.z+1)⟩

def query (P : Product) (a : Nat) (X Y : Matrix) (mem : Mem) (i j : Nat) :=
  descend P.m P.r P.c (P.read a X Y mem) P.depth P.s
    (view (view mem (P.A.space P.r)) (P.B.space P.c)) 0 1 i j

theorem read_spec {P : Product} {X Y U V : Matrix} {mem : Mem}
    (hx : Same P.n P.d U X) (hy : Same P.w P.d V Y)
    (hm : Agrees P.body mem (P.build X Y)) (a : Nat) :
    FactorSpec P.m P.r P.c P.z P.depth 0 1 X Y (P.read a U V mem) := by
  intro path i j hi hj
  rw [body,build] at hm
  rw [← P.aDims.1,← P.aDims.2] at hx
  rw [← P.bDims.1,← P.bDims.2] at hy
  have ea := Index.query_eq hx (left_part hm) hi a path
  have eb := Index.query_eq hy (left_part (right_part hm)) hj a path
  have ah : P.A.t.chain P.A.k path X = (left P.m).chain P.depth path X := by
    rw [P.aTile,P.ak,Tile.grouped_chain]; rfl
  have bh : P.B.t.chain P.B.k path Y = (right P.m).chain P.depth path Y := by
    rw [P.bTile,P.bk,Tile.grouped_chain]; rfl
  rw [P.az,ah] at ea
  rw [P.bz,bh] at eb
  rw [Nat.one_mul,Nat.zero_add]
  apply sumI_congr
  intro l hl
  rw [ea l hl,eb l hl]

theorem query_eq {P : Product} {X Y U V : Matrix} {mem : Mem} {i j : Nat}
    (hx : Same P.n P.d U X) (hy : Same P.w P.d V Y)
    (hm : Agrees P.body mem (P.build X Y)) (hi : i < P.n) (hj : j < P.w) (a : Nat) :
    (P.query a U V mem i j).val = entry P.d X Y i j := by
  have hs := read_spec hx hy hm a
  rw [body,build] at hm
  exact descend_eq hs (right_part (right_part hm)) hi hj

theorem query_time (P : Product) (a : Nat) (U V : Matrix) (mem : Mem) (i j : Nat) :
    (P.query a U V mem i j).time + 128 ≤ P.time a :=
  descend_time (f := P.read a U V mem) (T := P.leafTime a)
    (fun _ _ _ => Nat.le_refl _) _ _ _ _ _ _ _ _ _ _

theorem preserves {P : Product} {X Y : Matrix} {mem : Mem} {i j : Nat}
    (hm : Agrees P.body mem (P.build X Y)) (hi : i < P.n) (hj : j < P.w) (a : Nat) :
    (P.query a X Y mem i j).val = entry P.d X Y i j ∧
      (P.query a X Y mem i j).time ≤ P.time a := by
  exact ⟨query_eq (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hm hi hj _,
    Nat.le_trans (Nat.le_add_right _ _) (P.query_time _ _ _ _ _ _)⟩

end Product
end RangeMode.Bulk
