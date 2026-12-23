module

public import Diameter.DiskTargets

@[expose] public section

/-!
# Merging partial farthest-distance records

Records carry a source and a score. They need not carry a target, and
source labels may be repeated. The two requirements are independent.
Every number must be achievable or bettered, and each required pair
must be covered by a number at its source.
-/

namespace Diameter

abbrev Records (X : Type) := List (X × Int)

namespace Records

open Planar.QCircuit Planar.Credit Meter

variable {X U : Type} {s : X → X → Int} {a b : Records X} {x y : X}
  {p q : X → X → Prop} {n k : Nat}

def Sound (s : X → X → Int) (a : Records X) :=
  ∀ t ∈ a, ∃ y, t.2 ≤ s t.1 y

def Pays (s : X → X → Int) (a : Records X) (x y : X) :=
  ∃ h, (x,h) ∈ a ∧ s x y ≤ h

structure Valid (s : X → X → Int) (a : Records X) (p : X → X → Prop) : Prop where
  sound : Sound s a
  covers : ∀ x y, p x y → Pays s a x y

theorem empty (no : ∀ x y, ¬p x y) : Valid s [] p :=
  ⟨fun _ h => by contradiction,fun x y h => (no x y h).elim⟩

theorem Valid.mono (v : Valid s a p) (le : ∀ x y, q x y → p x y) :
    Valid s a q := ⟨v.sound,fun x y h => v.covers x y (le x y h)⟩

theorem Pays.subset (p : Pays s a x y) (le : a ⊆ b) : Pays s b x y := by
  obtain ⟨h,m,g⟩ := p
  exact ⟨h,le m,g⟩

theorem Valid.append (v : Valid s a p) (w : Valid s b q) :
    Valid s (a++b) (fun x y => p x y ∨ q x y) := by
  constructor
  · intro z h
    exact (List.mem_append.mp h).elim (v.sound z) (w.sound z)
  rintro x y (h|h)
  · exact (v.covers _ _ h).subset (List.subset_append_left ..)
  exact (w.covers _ _ h).subset (List.subset_append_right ..)

def union (l : List U) (r : U → X → X → Prop) (x y : X) :=
  ∃ i ∈ l, r i x y

theorem collect {l : List U} {f : U → Meter (Records X)} {r : U → X → X → Prop}
    (v : ∀ i ∈ l, Valid s (f i).out (r i)) :
    Valid s (gatherAll l f).out (union l r) := by
  constructor
  · intro z m
    obtain ⟨i,h,u⟩ := (gatherAll_mem f).mp m
    exact (v i h).sound _ u
  rintro x y ⟨i,m,u⟩
  exact ((v i m).covers _ _ u).subset fun {_} h => (gatherAll_mem f).mpr ⟨i,m,h⟩

def emit (I : Index U n) (src : U → X) (eval : U → Meter Int) : Meter (Records X) :=
  (batch I.list fun i =>
    let z := eval i
    (⟨(src i,z.out),z.work+3⟩ : Meter (X × Int))).add (n+1)

theorem emit_spec (I : Index U n) (src : U → X) (eval : U → Meter Int)
    {c : Nat} (test : ∀ i Z, Z ≤ (eval i).out ↔ ∃ y, p (src i) y ∧ Z ≤ s (src i) y)
    (complete : ∀ x y, p x y → ∃ i, src i = x) (cost : ∀ i, (eval i).work ≤ c) :
    let z := emit I src eval
    Valid s z.out p ∧ z.work ≤ n+1+(1+(2+(c+3))*n) ∧ z.out.length = n := by
  let f (i : U) := (⟨(src i,(eval i).out),(eval i).work+3⟩ : Meter (X × Int))
  have bill := batch_cost (xs:=I.list) (f:=f) (fun i _ => Nat.add_le_add_right (cost i) 3)
  rw [I.length] at bill
  refine ⟨⟨?_,?_⟩,Nat.add_le_add_left bill _,(batch_length f).trans I.length⟩
  · intro z m
    obtain ⟨i,_,rfl⟩ := (batch_mem f).mp m
    obtain ⟨y,_,le⟩ := (test i _).mp (Int.le_refl _)
    exact ⟨y,le⟩
  intro x y b
  obtain ⟨i,rfl⟩ := complete _ _ b
  exact ⟨_,(batch_mem f).mpr ⟨i,I.all _,rfl⟩,(test i _).mpr ⟨y,b,Int.le_refl _⟩⟩

def harvest (I : Index X n) (a : Records X) : Meter (X → Int) :=
  let u := Scatter.build I Prod.fst a
  let e := Slots.store I fun x => highest (fun z => unit z.2) (u.out x)
  ⟨Slots.atKey I e.out,u.work+e.work+3⟩

def harvestCost (n k l : Nat) :=
  Scatter.fee n k l + (n+1+(1+3*n+2*l))+3

theorem harvest_spec (I : Index X n) (cap : n ≤ 2^k)
    (valid : Valid s a (fun _ _ => True)) :
    let e := harvest I a
    (∀ x Z, Z ≤ e.out x ↔ ∃ y, Z ≤ s x y) ∧ e.work ≤ harvestCost n k a.length := by
  let u := Scatter.build I Prod.fst a
  let f (x) := highest (fun z => unit z.2) (u.out x)
  have full (x : X) : u.out x ≠ [] := by
    obtain ⟨h,m,_⟩ := valid.covers x x trivial
    have l : (x,h) ∈ u.out x := (Scatter.mem ..).mpr ⟨m,rfl⟩
    exact List.ne_nil_of_mem l
  constructor
  · intro x Z
    simp only [harvest,Slots.load]
    rw [highest_spec _ Z (full x)]
    simp only [u,unit,Scatter.mem]
    constructor
    · rintro ⟨⟨y,h⟩,⟨m,eq⟩,le⟩
      change y = x at eq
      subst y
      obtain ⟨t,l⟩ := valid.sound _ m
      exact ⟨t,Int.le_trans le l⟩
    rintro ⟨y,le⟩
    obtain ⟨h,m,t⟩ := valid.covers x y trivial
    exact ⟨(x,h),⟨m,rfl⟩,Int.le_trans le t⟩
  have time : total (fun x => (f x).work) I.list ≤ 2*a.length := by
    apply Nat.le_trans (total_le _ _ _ (fun x _ => highest_work (g:=fun z => unit z.2)
      (full x) (fun _ _ => Nat.le_refl 1)))
    rw [total_scale]
    exact Nat.mul_le_mul_left _ (Scatter.unique _ _ _ I.unique)
  simp only [harvest,Slots.store,Meter.add_work,array,I.length,harvestCost]
  exact Nat.add_le_add_right (Nat.add_le_add (Scatter.cost cap _ _ _)
    (Nat.add_le_add_left (Nat.add_le_add_left time _) _)) _

end Records
end Diameter
