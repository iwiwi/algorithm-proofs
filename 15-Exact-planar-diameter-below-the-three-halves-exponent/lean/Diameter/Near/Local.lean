module

public import Diameter.Signed.Stride

@[expose] public section

/-!
# Global distances within a tiny patch, without a length constraint
-/

namespace Diameter.Near

open Planar.QCircuit Planar.Credit Meter

variable {V : Type} {H : Graph V} {δ : V → V → Int} {xs : List (Tiny.Data V)}
  {z t R : Nat}

open Tiny.Data

abbrev Answers (V : Type) := Records (V × V)

def Complete (δ : V → V → Int) (l : Answers V) (p : V → V → Prop) :=
  (∀ a ∈ l, a.2 = δ a.1.1 a.1.2) ∧ ∀ x y, p x y → ((x,y),δ x y) ∈ l

theorem union {T : Type u} {l : List T} {p : T → V → V → Prop}
    {r : V → V → Prop} {f : T → Meter (Answers V)}
    (valid : ∀ i ∈ l, Complete δ (f i).out (p i))
    (covers : ∀ x y, r x y → ∃ i ∈ l, p i x y) :
    Complete δ (Wide.gather l f).out r := by
  constructor
  · intro a m
    obtain ⟨i,h,s⟩ := Wide.gathered.mp m
    exact (valid i h).1 _ s
  intro x y h
  obtain ⟨i,s,q⟩ := covers x y h
  exact Wide.gathered.mpr ⟨i,s,(valid i s).2 x y q⟩

variable [Inhabited V] (d : Tiny.Data V) (w : V → Nat → Int)

def entry (x y : V) : Meter ((V × V) × Int) :=
  let a := d.get x y
  let b := lowest (fun j =>
    let q := d.get (d.port j) y
    (⟨w x j+q.out,q.work+8⟩ : Meter Int)) (List.range d.ports.length)
  ⟨((x,y),min a.out b.out),a.work+b.work+2*d.ports.length+9⟩

def entries (d : Tiny.Data V) (w : V → Nat → Int) :=
  Wide.gather d.points fun x => batch d.points (entry d w x)

def pairFee (z t : Nat) := (8+12*z)+(1+((8+12*z)+8+2)*t)+2*t+9
def entriesFee (z t : Nat) := 1+(3+(1+(2+pairFee z t)*z)+z)*z

variable {d w} (a : Tiny.World H xs) (metric : Realizes H δ) (m : d ∈ xs)
    (size : d.Size z t R) (good : ∀ x ∈ d.points, ∀ j, j < d.ports.length →
      w x j = δ x (d.port j))

include a metric m size good

theorem entry_spec (x : V) (l : x ∈ d.points) (y : V) (r : y ∈ d.points) :
    (entry d w x y).out = ((x,y),δ x y) ∧ (entry d w x y).work ≤ pairFee z t := by
  have ne := (a.valid _ m).nonempty _ r
  have b : List.range d.ports.length ≠ [] := by simpa using ne
  let offer (j : Nat) : Meter Int :=
    let q := d.get (d.port j) y
    ⟨w x j+q.out,q.work+8⟩
  have opt (Z : Int) :
      Z ≤ min (d.get x y).out (lowest offer (List.range d.ports.length)).out ↔
        Z ≤ δ x y := by
    rw [options a metric m (u:=some x) (x:=x) ⟨rfl,l⟩ r,Int.le_min,lowest_spec _ _ b]
    simp only [direct,value,List.mem_range]
    refine and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun hj => ?_)
    simp only [offer,good x l j hj]
  have c := lowest_work (g:=offer) b (fun j _ => Nat.add_le_add_right
    (size.read (d.port j) y) 8)
  rw [List.length_range] at c
  refine ⟨congrArg (fun u => ((x,y),u)) (Int.le_antisymm ((opt _).mp (Int.le_refl _))
    ((opt _).mpr (Int.le_refl _))),?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (size.read x y)
    (Nat.le_trans c (Nat.add_le_add_left (Nat.mul_le_mul_left _ size.ports) _)))
    (Nat.mul_le_mul_left _ size.ports)) _

theorem entries_spec : Complete δ (entries d w).out (fun x y => x ∈ d.points ∧ y ∈ d.points) ∧
    (entries d w).work ≤ entriesFee z t ∧ (entries d w).out.length ≤ z*z := by
  let row (x) := batch d.points (entry d w x)
  have spec := entry_spec a metric m size good
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e h
    obtain ⟨x,l,t⟩ := Wide.gathered.mp h
    obtain ⟨y,r,rfl⟩ := (batch_mem _).mp t
    rw [(spec x l y r).1]
  · rintro x y ⟨l,r⟩
    exact Wide.gathered.mpr ⟨x,l,(batch_mem _).mpr ⟨y,r,(spec x l y r).1⟩⟩
  obtain ⟨c,h⟩ := Wide.fee (f:=row) (xs:=d.points) (fun x l =>
    Nat.le_trans (batch_cost (f:=entry d w x) (fun y r => (spec x l y r).2))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ size.points) _))
    (fun _ _ => Nat.le_trans (Nat.le_of_eq (batch_length _)) size.points)
  exact ⟨Nat.le_trans c (Nat.add_le_add_left (Nat.mul_le_mul_left _ size.points) _),
    Nat.le_trans h (Nat.mul_le_mul_left _ size.points)⟩

end Diameter.Near
