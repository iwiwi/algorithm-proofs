module

public import Diameter.Meter

@[expose] public section

/-!
# Traversing an input list with a metered filter and map
-/

namespace Diameter.Meter

variable {X Y Z : Type} {xs : List X} {f : X → Meter (Option Y)}
  {g : X → Meter Y} {k : Nat} {y : Y}

def gather (f : X → Meter (Option Y)) : List X → Meter (List Y)
  | [] => ⟨[],1⟩
  | x::xs =>
    let y := f x
    let rest := gather f xs
    ⟨match y.out with
      | some z => z::rest.out
      | none => rest.out, y.work+rest.work+2⟩

theorem gather_cost (small : ∀ x ∈ xs, (f x).work ≤ k) :
    (gather f xs).work ≤ 1+xs.length*(k+2) := by
  induction xs with
  | nil => simp [gather]
  | cons x xs ih =>
    have := ih (fun _ m => small _ (.tail _ m))
    have := small _ (.head _)
    rw [gather,List.length_cons,Nat.succ_mul xs.length]
    dsimp only
    omega

theorem gather_mem : y ∈ (gather f xs).out ↔ ∃ x ∈ xs, (f x).out = some y := by
  induction xs with
  | nil => simp [gather]
  | cons x xs ih =>
    rw [gather]
    dsimp only
    split
    next z h => simp [ih,h,eq_comm]
    next h => simp [ih,h]

theorem gather_sub {u : X → Z} {v : Y → Z}
    (respects : ∀ x ∈ xs, ∀ y, (f x).out = some y → v y = u x) :
    ((gather f xs).out.map v).Sublist (xs.map u) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    have sub := ih (fun a b => respects _ (.tail _ b))
    rw [gather,List.map_cons]
    dsimp only
    split
    next z h =>
      rw [List.map_cons,respects _ (.head _) z h]
      exact sub.cons_cons _
    next => exact sub.cons _

theorem gather_len (f : X → Meter (Option Y)) (xs : List X) :
    (gather f xs).out.length ≤ xs.length := by
  have := (gather_sub (xs:=xs) (f:=f) (u:=fun _ => ()) (v:=fun _ => ())
    (fun _ _ _ _ => rfl)).length_le
  simpa using this

def visit (g : X → Meter Y) : List X → Meter (List Y)
  | [] => ⟨[],1⟩
  | x::xs =>
    let y := g x
    let rest := visit g xs
    ⟨y.out::rest.out,y.work+rest.work+2⟩

theorem visit_cost (small : ∀ x ∈ xs, (g x).work ≤ k) :
    (visit g xs).work ≤ 1+xs.length*(k+2) := by
  induction xs with
  | nil => simp [visit]
  | cons x xs ih =>
    have := ih (fun _ m => small _ (.tail _ m))
    have := small _ (.head _)
    rw [visit,List.length_cons,Nat.succ_mul xs.length]
    dsimp only
    omega

theorem visit_out (g : X → Meter Y) (xs : List X) :
    (visit g xs).out = xs.map (fun x => (g x).out) := by
  induction xs <;> simp_all [visit]

end Diameter.Meter
