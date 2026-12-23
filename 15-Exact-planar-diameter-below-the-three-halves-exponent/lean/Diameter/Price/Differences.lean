module

public import Diameter.Price.Bins

@[expose] public section

/-!
# Precomputed maxima of column differences
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

variable {X : Type} {n k : Nat} {I : Index X n} {H : Graph X} {x y : X} {c : Int}

variable {xs ys : List X} {a : Zone X} {u p : Nat} {v w : X}

section

variable {Y : Type} [Inhabited Y]

def keyed (I : Index X n) (xs : List X) (f : X → Meter Y) :=
  let v := batch xs fun x =>
    let r := f x
    ⟨(x,r.out),r.work+1⟩
  (putAll I v.out).add (v.work+2)

def keyFee (k u p : Nat) := 1+(2+(p+1))*u+2+putFee k u

theorem at_keyed (I : Index X n) (f : X → Meter Y) (m : x ∈ xs) :
    (atVertex I (keyed I xs f).out x).out = (f x).out := by
  let g (x) : Meter (X × Y) := ⟨(x,(f x).out),(f x).work+1⟩
  have h := put_spec I (x:=x) (xs:=(batch xs g).out)
    ⟨_,(batch_mem g).mpr ⟨_,m,rfl⟩⟩
  obtain ⟨v,_,e⟩ := (batch_mem _).mp h
  obtain ⟨rfl,d⟩ := Prod.mk.inj e
  exact d.symm

theorem keyed_cost (cap : n ≤ 2^k) (I : Index X n) (f : X → Meter Y) (h : xs.length ≤ u)
    (cost : ∀ x ∈ xs, (f x).work ≤ p) : (keyed I xs f).work ≤ keyFee k u p := by
  let g (x) : Meter (X × Y) := ⟨(x,(f x).out),(f x).work+1⟩
  have c := put_work cap I (batch xs g).out
  rw [batch_length] at c
  have d := batch_cost (xs:=xs) (f:=g) (fun x m => Nat.add_le_add_right (cost x m) 1)
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.le_trans d (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)) _)
    (Nat.le_trans c (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _))

end

def gap (I : Index X n) (a : Zone X) (v w x : X) : Meter Int :=
  let d := Zone.get I a x v
  let b := Zone.get I a x w
  ⟨d.out-b.out,d.work+b.work+2⟩

def differences (I : Index X n) (a : Zone X) (xs ys : List X) :=
  keyed I ys fun v => keyed I ys fun w => highest (gap I a v w) xs

def diffFee (k u : Nat) :=
  keyFee k u (keyFee k u (1+(Zone.getFee k+Zone.getFee k+2+1)*u))

theorem differences_cost (cap : n ≤ 2^k) (I : Index X n) (a : Zone X)
    (h : xs.length ≤ u) (p : ys.length ≤ u) :
    (differences I a xs ys).work ≤ diffFee k u := by
  apply keyed_cost cap I _ p
  intro v _
  apply keyed_cost cap I _ p
  intro w _
  by_cases e : xs = []
  · subst xs; simp only [highest]; omega
  exact Nat.le_trans (highest_work e (fun x _ => Nat.add_le_add_right (Nat.add_le_add
    (Zone.get_cost I cap a x v) (Zone.get_cost I cap a x w)) 2))
    (Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_left ..))

def exceeds (I : Index X n) (d : Trie Table) (s : Table) (v w : X) : Meter Int :=
  let r := atVertex I d v
  let b := atVertex I r.out w
  let j := atVertex I s v
  let z := atVertex I s w
  ⟨b.out+j.out-z.out,r.work+b.work+j.work+z.work+4⟩

def test (I : Index X n) (d : Trie Table) (s : Table) (v : X) (ys : List X) :=
  highest (exceeds I d s v) ys

def testFee (k u : Nat) := (k+1+(k+1)+(k+1)+(k+1)+4+1)*u

theorem test_cost (cap : n ≤ 2^k) (I : Index X n) (d : Trie Table) (s : Table) (v : X)
    (h : ys.length ≤ u) (e : ys ≠ []) : (test I d s v ys).work ≤ testFee k u :=
  Nat.le_trans (highest_work e (fun _ _ => Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (read_fee cap ..) (read_fee cap ..)) (read_fee cap ..)) (read_fee cap ..)) 4))
    (Nat.mul_le_mul_left _ h)

theorem test_spec (I : Index X n) (a : Zone X) (s : Table)
    (e : xs ≠ []) (m : v ∈ ys) :
    1 ≤ (test I (differences I a xs ys).out s v ys).out ↔
      ∃ w ∈ ys, ∃ x ∈ xs, score I a s x w < score I a s x v := by
  rw [test,highest_spec _ _ (List.ne_nil_of_mem m)]
  apply exists_congr
  intro w
  refine and_congr_right fun hw => ?_
  simp only [exceeds,differences,at_keyed _ _ m,at_keyed _ _ hw]
  rw [show 1 ≤ (highest (gap I a v w) xs).out +
        (atVertex I s v).out - (atVertex I s w).out ↔
      1+(atVertex I s w).out-(atVertex I s v).out ≤ (highest (gap I a v w) xs).out by omega,
    highest_spec _ _ e]
  apply exists_congr
  intro x
  refine and_congr_right fun _ => ?_
  simp only [score,Zone.dist,price,gap]
  omega

/-- Include the fallback itself among the choices. -/
def choose (f : X → Meter Int) (x : X) : List X → Meter (X × Int)
  | [] =>
    let r := f x
    ⟨(x,r.out),r.work+2⟩
  | y::ys =>
    let r := choose f x ys
    let b := f y
    ⟨if b.out ≤ r.out.2 then (y,b.out) else r.out,r.work+b.work+3⟩

theorem choose_spec (f : X → Meter Int) (x : X) (ys : List X) :
    let v := (choose f x ys).out
    v.1 ∈ x::ys ∧ v.2 = (f v.1).out ∧ ∀ y ∈ x::ys, v.2 ≤ (f y).out := by
  induction ys with
  | nil => simp [choose]
  | cons y ys ih =>
    dsimp only at *
    rw [choose]
    dsimp only
    split <;> simp only [List.mem_cons] at * <;> grind

theorem choose_cost (f : X → Meter Int) (x : X) (h : ys.length ≤ u)
    (sm : ∀ y, (f y).work ≤ p) :
    (choose f x ys).work ≤ p+2+(p+3)*u := by
  apply Nat.le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
  clear h
  induction ys with
  | nil => simpa [choose] using sm x
  | cons y ys ih =>
    have := sm y
    rw [choose,List.length_cons,Nat.mul_succ]
    dsimp only;omega

end Diameter.Price
