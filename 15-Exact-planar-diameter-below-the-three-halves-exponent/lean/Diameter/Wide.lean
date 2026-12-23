module

public import Diameter.Records

@[expose] public section

/-!
# Metering lists of patches with local vertex and dart types
-/

namespace Diameter

variable {T : Type u} {Z : Type v} {xs : List T} {n m : Nat}

theorem sumOf_le {f g : T → Nat} (p : ∀ x ∈ xs, f x ≤ g x) :
    sumOf f xs ≤ sumOf g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [sumOf_cons,sumOf_cons]
    exact Nat.add_le_add (p _ (List.mem_cons_self ..)) (ih fun t l => p _ (List.mem_cons_of_mem _ l))

theorem sumOf_fixed (xs : List T) (n : Nat) : sumOf (fun _ => n) xs = n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [sumOf_cons,List.length_cons,ih,Nat.mul_succ,Nat.add_comm]

theorem sumOf_max {f : T → Nat} (p : ∀ x ∈ xs, f x ≤ n) :
    sumOf f xs ≤ n*xs.length := (sumOf_fixed xs n) ▸ sumOf_le (g:=fun _ => n) p

theorem sumOf_add (xs : List T) (f g : T → Nat) :
    sumOf (fun x => f x + g x) xs = sumOf f xs + sumOf g xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [sumOf_cons,ih];omega

theorem sumOf_mul (xs : List T) (n : Nat) (f : T → Nat) :
    sumOf (fun x => n*f x) xs = n*sumOf f xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [sumOf_cons,ih,Nat.mul_add]

theorem sumOf_flat (xs : List T) (f : T → List Z) (g : Z → Nat) :
    sumOf g (xs.flatMap f) = sumOf (fun x => sumOf g (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,sumOf_append,ih,sumOf_cons]

namespace Wide

def build (xs : List T) (f : T → Meter Z) : Meter (List Z) :=
  ⟨xs.map (fun x => (f x).out),1+sumOf (fun x => 2+(f x).work) xs⟩

theorem mem {f : T → Meter Z} {z : Z} :
    z ∈ (build xs f).out ↔ ∃ x ∈ xs, (f x).out = z := List.mem_map

theorem size (xs : List T) (f : T → Meter Z) :
    (build xs f).out.length = xs.length := List.length_map _

theorem cost {f : T → Meter Z} (p : ∀ x ∈ xs, (f x).work ≤ n) :
    (build xs f).work ≤ 1+(2+n)*xs.length :=
  Nat.add_le_add_left (sumOf_max fun x e => Nat.add_le_add_left (p x e) 2) _

def gather (xs : List T) (f : T → Meter (List Z)) : Meter (List Z) :=
  ⟨xs.flatMap (fun x => (f x).out),1+sumOf (fun x => 3+(f x).work+(f x).out.length) xs⟩

theorem gathered {f : T → Meter (List Z)} {z : Z} :
    z ∈ (gather xs f).out ↔ ∃ x ∈ xs, z ∈ (f x).out := List.mem_flatMap

theorem length (xs : List T) (f : T → Meter (List Z)) :
    (gather xs f).out.length = sumOf (fun x => (f x).out.length) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((f x).out ++ (gather xs f).out).length = _
    rw [List.length_append,ih,sumOf_cons]

theorem fee {f : T → Meter (List Z)} (p : ∀ x ∈ xs, (f x).work ≤ n)
    (q : ∀ x ∈ xs, (f x).out.length ≤ m) :
    (gather xs f).work ≤ 1+(3+n+m)*xs.length ∧ (gather xs f).out.length ≤ m*xs.length :=
  ⟨Nat.add_le_add_left (sumOf_max fun x e =>
    Nat.add_le_add (Nat.add_le_add_left (p x e) 3) (q x e)) _,by rw [length];exact sumOf_max q⟩

variable {X : Type} {s : X → X → Int} {f : T → Meter (Records X)}

theorem records {r : T → X → X → Prop} (v : ∀ i ∈ xs, Records.Valid s (f i).out (r i)) :
    Records.Valid s (gather xs f).out (fun x y => ∃ i ∈ xs, r i x y) := by
  constructor
  · intro z m
    obtain ⟨i,h,u⟩ := gathered.mp m
    exact (v i h).sound _ u
  rintro x y ⟨i,m,u⟩
  exact ((v i m).covers _ _ u).subset fun {_} h => gathered.mpr ⟨i,m,h⟩

end Wide
end Diameter
