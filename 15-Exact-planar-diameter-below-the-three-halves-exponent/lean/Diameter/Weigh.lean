module

public import Diameter.Buckets

@[expose] public section

namespace Diameter.Components

open Planar.QCircuit Planar.Credit Cycles

variable {V D F : Type} {n h f k : Nat} {A : Layout V D} {face : D → F}
  {p : V → Bool} {P : V → Prop} {x : V}

/-- Class membership and weight, defined also at excluded vertices.
An excluded vertex has empty class of weight zero. -/
structure Classes (V : Type) where
  group : V → V → Bool
  mass : V → Nat

structure Weighed (A : Layout V D) (I : Index V n) (w : V → Nat) (P : V → Prop)
    (C : Classes V) : Prop where
  group : ∀ x y, C.group x y = true ↔ A.Component P x y
  mass : ∀ x, C.mass x = I.mass w (A.Component P x)

def weigh (A : Layout V D) (I : Index V n) (J : Index D h) (p : V → Bool)
    (w : V → Nat) (k : Nat) : Meter (Classes V) :=
  let z := labels A I J p k
  let id := name I z.out
  let b := Buckets.build I id (fun x => if p x then w x else 0) n
  ⟨⟨fun x y => p x && p y && decide (id x = id y),
    fun x => if p x then (Meter.read b.out (id x)).out else 0⟩,z.work+b.work+4⟩

def price (n h k : Nat) := charge n h k + Buckets.fee n n k + 4

theorem weigh_spec (S : A.Valid face) (I : Index V n) (J : Index D h)
    (w : V → Nat) (ok : ∀ x, p x = true ↔ P x) (cap : n+h < 2^k) :
    let z := weigh A I J p w k
    Weighed A I w P z.out ∧ z.work ≤ price n h k := by
  obtain ⟨group,small,t⟩ := solve S I J ok cap
  let id := name I (labels A I J p k).out
  obtain ⟨v,b⟩ := Buckets.build_spec I small (fun x => if p x then w x else 0)
    (k:=k) (by omega)
  refine ⟨⟨?_,?_⟩,Nat.add_le_add_right (Nat.add_le_add t b) _⟩
  · intro x y
    simp only [weigh,Bool.and_eq_true,decide_eq_true_eq,ok,group x y,and_assoc]
  intro x
  dsimp only [weigh]
  split
  next hx =>
    rw [v _ (small x)]
    unfold Index.mass
    apply total_congr
    intro y _
    have eq : A.Component P x y ↔ P y ∧ id y = id x := by
      rw [group x y]
      exact ⟨fun h => ⟨h.2.1,h.2.2.symm⟩,fun h => ⟨(ok _).mp hx,h.1,h.2.symm⟩⟩
    by_cases g : P y <;> by_cases e : id y = id x <;>
      simp [eq,ok,g,show name I (labels A I J p k).out = id from rfl,e]
  next bad =>
    exact (I.zero w (fun _ h => bad ((ok _).mpr h.1))).symm

def group (A : Layout V D) (I : Index V n) (J : Index D h) (p : V → Bool)
    (x : V) (k : Nat) : Meter (V → Bool) :=
  let z := labels A I J p k
  let id := name I z.out
  ⟨fun y => p x && p y && decide (id x = id y),z.work+3⟩

theorem group_spec (S : A.Valid face) (I : Index V n) (J : Index D h) (x : V)
    (ok : ∀ x, p x = true ↔ P x) (cap : n+h < 2^k) :
    let z := group A I J p x k
    (∀ y, z.out y = true ↔ A.Component P x y) ∧ z.work ≤ charge n h k+3 := by
  obtain ⟨g,_,b⟩ := solve S I J ok cap
  exact ⟨fun y => by simp [group,ok,g x y,and_assoc],Nat.add_le_add_right b _⟩

end Diameter.Components
