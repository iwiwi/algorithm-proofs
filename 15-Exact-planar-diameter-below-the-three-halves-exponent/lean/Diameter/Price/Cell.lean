module

public import Diameter.Price.Differences

@[expose] public section

/-!
# Compressed and exhaustive offers within a rectangle
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

variable {X : Type} {n k : Nat} {I : Index X n} {H : Graph X} {x y : X} {c : Int}

variable {xs ys : List X} {a : Zone X} {u r : Nat} {v w : X}

def whole (I : Index X n) (a : Zone X) (s : Table) (xs ys : List X) :=
  gatherAll xs fun x => batch ys (propose I a s x)

def single (I : Index X n) (a : Zone X) (s : Table) (xs : List X) (v : X) :=
  batch xs fun x => propose I a s x v

def Applies (I : Index X n) (a : Zone X) (s : Table) (xs ys : List X) (x : X) (z : Int) :=
  x ∈ xs ∧ ∃ w ∈ ys, score I a s x w ≤ z

theorem whole_spec (I : Index X n) (a : Zone X) (s : Table) (xs ys : List X) (x : X) (z : Int) :
    Found (whole I a s xs ys).out x z ↔ Applies I a s xs ys x z := by
  constructor
  · rintro ⟨b,m,h⟩
    obtain ⟨u,p,q⟩ := (gatherAll_mem _).mp m
    obtain ⟨w,mw,e⟩ := (batch_mem _).mp q
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨p,w,mw,h⟩
  rintro ⟨p,w,mw,h⟩
  exact ⟨_,(gatherAll_mem _).mpr ⟨x,p,(batch_mem _).mpr ⟨w,mw,rfl⟩⟩,h⟩

theorem single_spec (I : Index X n) (a : Zone X) (s : Table) (x : X) (z : Int)
    (m : v ∈ ys) (low : ∀ w ∈ ys, ∀ y ∈ xs, score I a s y v ≤ score I a s y w) :
    Found (single I a s xs v).out x z ↔ Applies I a s xs ys x z := by
  change Found _ x z ↔ x ∈ xs ∧ _
  have e : Found (single I a s xs v).out x z ↔ x ∈ xs ∧ score I a s x v ≤ z := by
    constructor
    · rintro ⟨b,m,h⟩
      obtain ⟨u,p,q⟩ := (batch_mem _).mp m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
      exact ⟨p,h⟩
    rintro ⟨p,h⟩
    exact ⟨_,(batch_mem _).mpr ⟨x,p,rfl⟩,h⟩
  rw [e]
  refine and_congr_right fun h => ⟨fun l => ⟨v,m,l⟩,?_⟩
  rintro ⟨w,hw,l⟩
  exact Int.le_trans (low w hw x h) l

def singleFee (k u : Nat) := 1+(2+(Zone.bidFee k+2))*u+u

theorem single_cost (cap : n ≤ 2^k) (I : Index X n) (a : Zone X) (s : Table) (v : X)
    (h : xs.length ≤ u) : volume (single I a s xs v) ≤ singleFee k u := by
  unfold single volume
  rw [batch_length]
  exact Nat.add_le_add (Nat.le_trans (batch_cost (fun x _ =>
    Nat.add_le_add_right (Zone.bid_cost I cap a s x v) 2))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)) h

theorem whole_cost (cap : n ≤ 2^k) (I : Index X n) (a : Zone X) (s : Table)
    (h : xs.length ≤ u) (m : ys.length ≤ u) :
    volume (whole I a s xs ys) ≤ pairFee k u := by
  have w (x) : (batch ys (propose I a s x)).work ≤ 1+(2+(Zone.bidFee k+2))*u :=
    Nat.le_trans (batch_cost (f:=propose I a s x)
      (fun y _ => Nat.add_le_add_right (Zone.bid_cost I cap a s x y) 2))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ m) _)
  obtain ⟨c,l⟩ := gatherAll_cost (xs:=xs) (fun x _ => w x)
    (fun x _ => by rw [batch_length];exact m)
  exact Nat.add_le_add (Nat.le_trans c (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _))
    (Nat.le_trans l (Nat.mul_le_mul_left _ h))

def cell (I : Index X n) (a : Zone X) (s : Table) (xs ys : List X)
    (d : Trie Table) : Meter (Offers X) :=
  match xs,ys with
  | [],_ => ⟨[],1⟩
  | _::_,[] => ⟨[],1⟩
  | x::_,y::tail =>
    let b := choose (Zone.offer I a s x) y tail
    let t := test I d s b.out.1 ys
    let q := if 1 ≤ t.out then whole I a s xs ys else single I a s xs b.out.1
    q.add (b.work+t.work+4)

def cellFee (k u : Nat) :=
  Zone.bidFee k+2+(Zone.bidFee k+3)*u+testFee k u+4+singleFee k u

theorem best (I : Index X n) (a : Zone X) (s : Table) (x y : X) (tail : List X) :
    let v := (choose (Zone.offer I a s x) y tail).out.1
    v ∈ y::tail ∧ ∀ w ∈ y::tail, score I a s x v ≤ score I a s x w := by
  obtain ⟨m,e,h⟩ := choose_spec (Zone.offer I a s x) y tail
  rw [e] at h
  exact ⟨m,h⟩

theorem cell_spec (I : Index X n) (a : Zone X) (s : Table)
    (xs ys : List X) (x : X) (z : Int) :
    Found (cell I a s xs ys (differences I a xs ys).out).out x z ↔
      Applies I a s xs ys x z := by
  cases xs with
  | nil => simp [cell,Found,Applies]
  | cons h ts =>
    cases ys with
    | nil => simp [cell,Found,Applies]
    | cons y tail =>
      obtain ⟨m,_⟩ := best I a s h y tail
      rw [cell,add_out]
      split
      · exact whole_spec ..
      next e =>
        apply single_spec I a s x z m
        intro w mw j mj
        exact Int.le_of_not_gt fun p => e ((test_spec I a s (by simp) m).mpr ⟨w,mw,j,mj,p⟩)

theorem cell_cost (cap : n ≤ 2^k) (I : Index X n) (a : Zone X) (s : Table)
    (h : xs.length ≤ u) (j : ys.length ≤ u)
    (pay : ∀ v ∈ ys, ∀ w ∈ ys, Switch I a s v w xs → pairFee k u ≤ r) :
    volume (cell I a s xs ys (differences I a xs ys).out) ≤ cellFee k u+r := by
  cases xs with
  | nil => simp only [volume,cell,List.length_nil,cellFee];omega
  | cons x ts =>
    cases ys with
    | nil => simp only [volume,cell,List.length_nil,cellFee];omega
    | cons y tail =>
      have e := choose_cost (Zone.offer I a s x) y
        (Nat.le_trans (Nat.le_succ _) j) (Zone.bid_cost I cap a s x)
      let v := (choose (Zone.offer I a s x) y tail).out.1
      have t := test_cost cap I (differences I a (x::ts) (y::tail)).out s v j (by simp)
      have m : v ∈ y::tail := (best I a s x y tail).1
      rw [cell]
      dsimp only
      split
      · next b =>
        obtain ⟨w,mw,q⟩ := (test_spec I a s (by simp) m).mp b
        have p := pay v m w mw ⟨x,ts,rfl,(best I a s x y tail).2 _ mw,q⟩
        have u' := whole_cost cap I a s h j
        simp only [volume,add_work,add_out,cellFee,v] at *
        omega
      · have u' := single_cost cap I a s v h
        simp only [volume,add_work,add_out,cellFee,v] at *
        omega

end Diameter.Price
