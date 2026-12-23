module

public import Diameter.ParentLeaves

@[expose] public section

/-!
# Aggregating a list with both a fixed and a variable charge

Count the length of the output in addition to local computation. A
layer has one fixed charge per parent and one per child.
-/

namespace Diameter

variable {T : Type u} {Z : Type} {a b : Nat}

def expense (r : Meter (List Z)) := r.work + r.out.length

theorem expense_add (q : Meter (List Z)) (s : Nat) : expense (q.add s) = s + expense q :=
  Nat.add_assoc ..

def gatherFee (a b n m : Nat) := 1+2*((3+a)*n+b*m)

theorem Wide.gatherBound {f : T → Meter (List Z)} {xs : List T} {u : T → Nat}
    (p : ∀ x ∈ xs, expense (f x) ≤ a+b*u x) :
    expense (Wide.gather xs f) ≤ gatherFee a b xs.length (sumOf u xs) := by
  have first : (Wide.gather xs f).work ≤ 1+((3+a)*xs.length+b*sumOf u xs) := by
    rw [←sumOf_fixed xs (3+a),←sumOf_mul,←sumOf_add]
    apply Nat.add_le_add_left
    apply sumOf_le
    intro x m
    have := p x m
    unfold expense at this
    omega
  have second : (Wide.gather xs f).out.length ≤ (3+a)*xs.length+b*sumOf u xs := by
    rw [←sumOf_fixed xs (3+a),←sumOf_mul,←sumOf_add,Wide.length]
    apply sumOf_le
    intro x m
    have := p x m
    unfold expense at this
    omega
  unfold expense gatherFee
  omega

def flatFee (a n : Nat) := 1+2*((3+a)*n)

theorem Wide.flatBound {f : T → Meter (List Z)} {xs : List T}
    (p : ∀ x ∈ xs, expense (f x) ≤ a) :
    expense (Wide.gather xs f) ≤ flatFee a xs.length := by
  have c := Wide.gatherBound (a:=a) (b:=0) (u:=fun _ => 0)
    (f:=f) (xs:=xs) (fun x h => by simpa using p x h)
  simpa [gatherFee,flatFee] using c

namespace Carve

open Planar.QCircuit Opening

variable {X Y : Type} {G : Layout X Y} {o : Origin G} {g : Layer G}
  {z r L k f : Nat}

def present (l : List (Patch G)) (x y : o.Point) :=
  ∃ v ∈ l, within v x y

def separate (g : Layer G) (x y : o.Point) :=
  present (parents g) x y ∧ ¬ present (children g) x y

theorem boundary (q : Refines r L k f g) {x y : o.Point} (c : separate g x y) :
    ∃ w ∈ g, ∃ u ∈ w.children, exterior u w.parent x y := by
  obtain ⟨⟨v,m,l,u⟩,no⟩ := c
  obtain ⟨w,p,rfl⟩ := List.mem_map.mp m
  obtain ⟨z,b,r⟩ := (q w p).members.vertices _ l
  exact ⟨_,p,_,b,r,u,fun h => no ⟨_,List.mem_flatMap.mpr ⟨_,p,b⟩,r,h⟩⟩

theorem children_len (g : Layer G) :
    (children g).length = sumOf (fun w => w.children.length) g := by
  induction g with
  | nil => rfl
  | cons w g ih =>
    change (w.children ++ children g).length = _
    rw [List.length_append,ih,sumOf_cons]

theorem parent_len (g : Layer G) : (parents g).length = g.length := List.length_map _

theorem layer_bound {s : o.Point → o.Point → Int}
    {p : Group G → Meter (Records o.Point)}
    (c : ∀ w ∈ g, Records.Valid s (p w).out (within w.parent) ∧
      expense (p w) ≤ a+b*w.children.length) :
    Records.Valid s (Wide.gather g p).out (present (parents g)) ∧
    expense (Wide.gather g p) ≤ gatherFee a b (parents g).length (children g).length := by
  rw [parent_len,children_len]
  refine ⟨(Wide.records (r:=fun w => within w.parent) (fun w m => (c w m).1)).mono ?_,
    Wide.gatherBound (u:=fun w => w.children.length) (fun w m => (c w m).2)⟩
  rintro x y ⟨_,m,r⟩
  obtain ⟨w,v,rfl⟩ := List.mem_map.mp m
  exact ⟨_,v,r⟩

end Carve
end Diameter
