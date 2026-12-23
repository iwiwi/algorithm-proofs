module

public import Diameter.RunSearch

@[expose] public section

/-!
# The direct cut scan on a cache miss

For every arc check whether its endpoints have settled in this
handle and read the tail's distance. A linear search in the local
prefix suffices. The extra factor is charged on misses only.
-/

namespace Diameter.Search

open Bid

variable {b : Block} {xs ys : List Bid} {u : Nat} {x : Bid} {e : Arc} {v : Nat}

def hits (b : Block) (v : Nat) := b.any (fun e => e.src == v || e.dst == v)

@[simp] theorem hits_true : hits b v = true ↔ Touch b v := by simp [hits,Touch]

def restrict (b : Block) (xs : List Bid) := xs.filter (fun x => hits b x.dst)

@[simp] theorem inside : x ∈ restrict b xs ↔ x ∈ xs ∧ Touch b x.dst := by
  simp [restrict]

theorem restrict_more (h : Touch b x.dst) (xs : List Bid) :
    restrict b (x::xs) = x::restrict b xs := by simp [restrict,h]

theorem restrict_same (h : ¬Touch b x.dst) (xs : List Bid) :
    restrict b (x::xs) = restrict b xs := by simp [restrict,h]

theorem restrict_unique (nd : (xs.map Bid.dst).Nodup) (b : Block) :
    ((restrict b xs).map Bid.dst).Nodup :=
  nd.sublist ((List.filter_sublist (l:=xs)).map _)

theorem restrict_offer (b : Block) (xs : List Bid) (x : Bid) :
    Offer b (restrict b xs) x ↔ Offer b xs x := by
  constructor
  · rintro ⟨e,em,y,ym,eq,no,out⟩
    refine ⟨e,em,y,(inside.mp ym).1,eq,?_,out⟩
    rintro ⟨z,m,ez⟩
    exact no ⟨z,inside.mpr ⟨m,e,em,.inr ez.symm⟩,ez⟩
  · rintro ⟨e,em,y,ym,eq,no,out⟩
    refine ⟨e,em,y,inside.mpr ⟨ym,e,em,.inl eq⟩,eq,?_,out⟩
    rintro ⟨z,m,ez⟩
    exact no ⟨z,(inside.mp m).1,ez⟩

theorem shift_known (c : Int) (v : Nat) (xs : List Bid) :
    Known (xs.map (shift c)) v ↔ Known xs v := by
  constructor
  · rintro ⟨x,m,e⟩
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    exact ⟨y,my,e⟩
  · rintro ⟨x,m,e⟩
    exact ⟨_,List.mem_map.mpr ⟨x,m,rfl⟩,e⟩

theorem shift_offer (b : Block) (xs : List Bid) (c : Int) (z : Bid) :
    Offer b (xs.map (shift c)) z ↔ ∃ x, Offer b xs x ∧ z = shift c x := by
  constructor
  · rintro ⟨e,m,y,h,s,no,rfl⟩
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp h
    rw [shift_known] at no
    exact ⟨_,⟨e,m,a,am,s,no,rfl⟩,by simp [shift,Int.add_assoc]⟩
  · rintro ⟨_,⟨e,m,y,h,s,no,rfl⟩,rfl⟩
    refine ⟨e,m,shift c y,List.mem_map.mpr ⟨y,h,rfl⟩,s,?_,by simp [shift,Int.add_assoc]⟩
    rwa [shift_known]

def lookup (v : Nat) : List Bid → Meter (Option Int)
  | [] => ⟨none,1⟩
  | x::xs => if x.dst = v then ⟨some x.cost,1⟩ else (lookup v xs).add 1

theorem lookup_work (v : Nat) (xs : List Bid) : (lookup v xs).work ≤ xs.length+1 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [lookup,List.length_cons]
    split <;> simp only [Meter.add_work] <;> omega

theorem lookup_mem (nd : (xs.map Bid.dst).Nodup) (v : Nat) (c : Int) :
    (lookup v xs).out = some c ↔ Bid.mk c v ∈ xs := by
  induction xs with
  | nil => simp [lookup]
  | cons x xs ih =>
    obtain ⟨no,h⟩ := List.nodup_cons.mp nd
    rw [lookup,List.mem_cons]
    split
    next eq =>
      have notIn : Bid.mk c v ∉ xs := fun m => no (List.mem_map.mpr ⟨_,m,eq.symm⟩)
      cases x with
      | mk a b =>
        simp only at eq
        subst b
        simp [notIn,eq_comm]
    next ne =>
      have diff : Bid.mk c v ≠ x := fun e => ne (by rw [←e])
      simp [ih h,diff]

theorem lookup_none (nd : (xs.map Bid.dst).Nodup) (v : Nat) :
    (lookup v xs).out = none ↔ ¬Known xs v := by
  constructor
  · rintro eq ⟨⟨c,w⟩,m,rfl⟩
    have := (lookup_mem nd w c).mpr m
    rw [eq] at this
    contradiction
  · intro no
    cases e : (lookup v xs).out with
    | none => rfl
    | some c => exact (no ⟨_,(lookup_mem nd _ _).mp e,rfl⟩).elim

def tryArc (xs : List Bid) (e : Arc) : Meter (Option Bid) :=
  let s := lookup e.src xs
  let t := lookup e.dst xs
  let candidate := match s.out,t.out with
    | some c,none => some ⟨c+e.cost,e.dst⟩
    | _,_ => none
  ⟨candidate,s.work+t.work+1⟩

def Active (xs : List Bid) (e : Arc) (x : Bid) :=
  ∃ y ∈ xs, e.src = y.dst ∧ ¬ Known xs e.dst ∧ x = ⟨y.cost+e.cost,e.dst⟩

theorem tryArc_spec (nd : (xs.map Bid.dst).Nodup) (e : Arc) :
    Bid.Best (Active xs e) (tryArc xs e).out ∧
    (tryArc xs e).work ≤ 3+2*xs.length := by
  have := lookup_work e.src xs
  have := lookup_work e.dst xs
  refine ⟨(Bid.exact _).change ?_,by dsimp only [tryArc]; omega⟩
  intro x
  constructor
  · unfold tryArc
    dsimp only
    split
    next c h z =>
      intro out
      exact ⟨_,(lookup_mem nd e.src c).mp h,rfl,(lookup_none nd e.dst).mp z,
        (Option.some.inj out).symm⟩
    next => intro bad; contradiction
  · rintro ⟨⟨c,v⟩,m,src,no,rfl⟩
    change e.src = v at src
    subst v
    rw [tryArc]
    dsimp only
    rw [(lookup_mem nd e.src c).mpr m,(lookup_none nd e.dst).mpr no]

def solve (b : Block) (xs : List Bid) := Bid.scan (tryArc xs) b

def solveFee (m r : Nat) := 1+(3+2*r+2)*m

theorem solve_spec (b : Block) (nd : (xs.map Bid.dst).Nodup) :
    Bid.Best (Offer b xs) (solve b xs).out ∧
    (solve b xs).work ≤ solveFee b.length xs.length :=
  Bid.scan_spec (q:=Active xs) (fun e _ => tryArc_spec nd e)

end Diameter.Search
