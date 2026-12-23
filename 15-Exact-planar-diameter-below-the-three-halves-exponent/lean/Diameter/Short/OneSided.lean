module

public import Diameter.Short.Marks

@[expose] public section

/-!
# An exact comparison of one-sided differences
-/

namespace Diameter.Short

open Meter Columns RowTable

/-- Under a one-sided inequality a zero total difference has no cancellation. -/
theorem balance {X : Type} (xs : List X) (f g c : X → Int)
    (p : ∀ i ∈ xs, f i ≤ g i) :
    (xs.map fun i => c i - f i).sum + (xs.map fun i => g i - c i).sum = 0 ↔
      ∀ i ∈ xs, f i = g i := by
  suffices 0 ≤ (xs.map fun i => c i - f i).sum + (xs.map fun i => g i - c i).sum ∧
      ((xs.map fun i => c i - f i).sum + (xs.map fun i => g i - c i).sum = 0 ↔
        ∀ i ∈ xs, f i = g i) from this.2
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ge,h⟩ := ih (fun i m => p i (List.mem_cons_of_mem _ m))
    have head := p _ List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.forall_mem_cons,←h]
    omega

def lower (r : Marks) (y : View) (i j : Nat) : Meter Int :=
  ⟨(stamp r (key y.p j) i).1 + Columns.first y.p j + (read y.l j).out - y.init,12⟩

def support (r : Marks) (y : View) (i : Nat) :=
  (lowest (lower r y i) (List.range y.p.size)).add (y.p.size+3)

def same (a : Library) (r : Marks) (y : View) (i : Nat) : Meter Bool :=
  let c := support r y i
  let s := sumTo a y (i+1)
  ⟨decide (0 ≤ c.out ∧ (stamp r (key y.p 0) i).2 + s.out = 0),c.work+s.work+10⟩

def supportFee (t : Nat) := t+3+(1+(12+2)*t)
def checkFee (n t b : Nat) := supportFee t+sumFee t b n+10

variable {a : Library} {x y : View} {n t b i j : Nat} {f g : Nat → Int}
  (dx : Describes a x f n t b) (dy : Describes a y g n t b)
include dx dy

theorem bound_spec (hi : i < n) (hj : j < y.p.size) :
    0 ≤ (lower (mark a n x).out y i j).out ↔ ∀ h, h < i+1 →
      normalized f h ≤ val a (key y.p j) h + Columns.first y.p j + (read y.l j).out - y.init := by
  have q := (stamped dx hi (dy.good.2 j hj)).1
    (y.init - Columns.first y.p j - (read y.l j).out)
  dsimp only [lower]
  constructor
  · intro ge h mh
    have low := q.mp (by omega) h mh
    omega
  intro ge
  have low := q.mpr (fun h mh => by have := ge h mh;omega)
  omega

theorem support_spec (hi : i < n) :
    let z := support (mark a n x).out y i
    (0 ≤ z.out ↔ ∀ h, h < i+1 → normalized f h ≤ normalized g h) ∧
     z.work ≤ supportFee t := by
  let l := lower (mark a n x).out y i
  obtain w := lowest_work (g:=l) (nonempty dy.good) (fun _ _ => Nat.le_refl 12)
  rw [List.length_range] at w
  refine ⟨(lowest_spec l 0 (nonempty dy.good)).trans ?_,
    Nat.add_le_add (Nat.add_le_add_right dy.ports _)
      (Nat.le_trans w (Nat.add_le_add_left (Nat.mul_le_mul_left _ dy.ports) _))⟩
  constructor
  · intro ge h mh
    apply (above dy (by omega) _).mpr
    exact fun j hj => (bound_spec dx dy hi hj).mp (ge j (List.mem_range.mpr hj)) h mh
  intro ge j m
  have hj := List.mem_range.mp m
  apply (bound_spec dx dy hi hj).mpr
  exact fun h mh => (above dy (by omega) _).mp (ge h mh) _ hj

theorem same_specification (hi : i < n) :
    let z := same a (mark a n x).out y i
    (z.out = true ↔ ∀ h, h < i+1 → normalized f h = normalized g h) ∧
      z.work ≤ checkFee n t b := by
  obtain ⟨cond,w⟩ := support_spec dx dy hi
  obtain ⟨s,v⟩ := sumTo_spec dy (j:=i+1) hi
  have q := (stamped dx hi (dy.good.2 0 dy.good.1)).2
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add w v) _⟩
  simp only [same,decide_eq_true_eq,cond,q,s]
  let c := val a (key y.p 0)
  have test (ge : ∀ h, h < i+1 → normalized f h ≤ normalized g h) :=
    balance (List.range (i+1)) (normalized f) (normalized g) c
      (fun _ m => ge _ (List.mem_range.mp m))
  constructor
  · rintro ⟨ge,eq⟩ h mh
    exact (test ge).mp eq h (List.mem_range.mpr mh)
  intro eq
  have ge : ∀ h, h < i+1 → normalized f h ≤ normalized g h :=
    fun h mh => Int.le_of_eq (eq h mh)
  exact ⟨ge,(test ge).mpr (fun _ m => eq _ (List.mem_range.mp m))⟩

end Diameter.Short
