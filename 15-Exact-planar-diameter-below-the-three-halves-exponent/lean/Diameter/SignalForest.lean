module

public import Diameter.DifferenceTable

@[expose] public section

/-!
# A rooted forest in a selected set of darts
-/

namespace Diameter.SignalForest

open Planar.QCircuit Seeded

variable {V D : Type} {A : Layout V D} {n h k : Nat} {I : Index V n} {J : Index D h}
  {start : V → Bool} {keep : D → Bool} {dist : V → Int}

def Reachable (A : Layout V D) (start : V → Bool) (keep : D → Bool) :=
  ∀ P : V → Prop, (∀ x, start x → P x) →
    (∀ d, keep d → P (A.End d) → P (A.vertex d)) → ∀ x, P x

def arcs (A : Layout V D) (J : Index D h) (keep : D → Bool) :=
  (J.list.filter keep).map fun d => Edge.mk (A.End d) (A.vertex d) 1

def seed (start : V → Bool) (x : V) : Option Int := if start x then some 0 else none

theorem arc {x y : V} {c : Int} : net (arcs A J keep) x y c ↔
    ∃ d, keep d ∧ A.End d = x ∧ A.vertex d = y ∧ c = 1 := by
  simp [net,arcs,J.all,eq_comm (a:=(1 : Int))]

theorem ready (q : Reachable A start keep) (J : Index D h) :
    Ready (net (arcs A J keep)) (seed start) := by
  refine ⟨?_,?_,?_⟩
  · intro y c e;unfold seed at e;split at e <;> simp_all
  · intro x y c e;obtain ⟨_,_,_,_,rfl⟩ := arc.mp e;decide
  apply q
  · intro x b;exact ⟨0,Seeded.seed (by simp [seed,b])⟩
  rintro d b ⟨_,u⟩
  exact ⟨_,more u (arc.mpr ⟨d,b,rfl,rfl,rfl⟩)⟩

def byDist (dist : V → Int) (x y : V) : Meter Bool := ⟨decide (dist x ≤ dist y),3⟩

theorem sorted (I : Index V n) (dist : V → Int) :
    Sort.Ordered (byDist dist) (fun x y => dist x ≤ dist y) I.list 3 :=
  ⟨fun _ _ _ _ => Int.le_total ..,fun _ _ _ _ _ _ => Int.le_trans,
    fun _ _ _ _ => ⟨decide_eq_true_iff,Nat.le_refl _⟩⟩

def find (A : Layout V D) (start : V → Bool) (incoming : V → List D)
    (dist : V → Int) (x : V) : Meter (Option D) :=
  let xs := incoming x
  let d := if start x then none else xs.find? (fun d => decide (dist (A.End d) < dist x))
  ⟨d,2+5*xs.length⟩

structure Plan (V D : Type) where
  order : List V
  via : V → Option D

structure Forest (A : Layout V D) (I : Index V n) (start : V → Bool)
    (keep : D → Bool) (dist : V → Int) (p : Plan V D) : Prop where
  perm : p.order.Perm I.list
  sorted : p.order.Pairwise (fun x y => dist x ≤ dist y)
  root : ∀ x, p.via x = none → start x
  lower : ∀ x d, p.via x = some d → keep d ∧ A.vertex d = x ∧ dist (A.End d) < dist x

def solve (A : Layout V D) (I : Index V n) (J : Index D h)
    (start : V → Bool) (keep : D → Bool) (k : Nat) : Meter (Plan V D) :=
  let ds := J.list.filter keep
  let z := Seeded.run I (arcs A J keep) (seed start) k
  let d := Seeded.read I z.out
  let t := Sort.order (byDist d) I.list
  let a := Scatter.build I A.vertex ds
  let b := Slots.store I (find A start a.out d)
  ⟨⟨t.out,Slots.atKey I b.out⟩,z.work+t.work+a.work+b.work+8*h+2*n+9⟩

def fee (n h k : Nat) :=
  Seeded.fee n h k + (2+(Sort.budget 3 (depth n)+2)*n) +
    Scatter.fee n k h + (2+(2+4)*n+5*h)+8*h+2*n+9

theorem choose (q : Reachable A start keep)
    (best : ∀ x, Seeded.Best (net (arcs A J keep)) (seed start) x (dist x)) (I : Index V n) :
    let a := (Scatter.build I A.vertex (J.list.filter keep)).out
    (∀ x, (find A start a dist x).out = none → start x) ∧
    ∀ x d, (find A start a dist x).out = some d →
      keep d ∧ A.vertex d = x ∧ dist (A.End d) < dist x := by
  have labels := (ready q J).labels
    (fun _ _ _ e => by obtain ⟨_,_,_,_,rfl⟩ := arc.mp e;decide) best
  constructor
  · intro x e
    simp only [find] at e
    by_cases h : start x
    · exact h
    rw [ite_eq_right h] at e
    rcases labels.link x with b|⟨y,c,z,lt,_⟩
    · simp [seed,h] at b
    obtain ⟨d,m,rfl,rfl,_⟩ := arc.mp z
    have bad := List.find?_eq_none.mp e d
      (Scatter.mem.mpr ⟨List.mem_filter.mpr ⟨J.all _,m⟩,rfl⟩)
    exact (bad (decide_eq_true lt)).elim
  intro x d e
  simp only [find] at e
  split at e
  · contradiction
  have hit := Scatter.mem.mp (List.mem_of_find?_eq_some e)
  have lt := List.find?_some e
  exact ⟨(List.mem_filter.mp hit.1).2,hit.2,of_decide_eq_true lt⟩

theorem spec (I : Index V n) (J : Index D h) (q : Reachable A start keep)
    (room : n+h < 2^k) :
    let z := solve A I J start keep k
    (∃ d, Forest A I start keep d z.out) ∧ z.work ≤ fee n h k := by
  let ds := J.list.filter keep
  let z := Seeded.run I (arcs A J keep) (seed start) k
  let d := Seeded.read I z.out
  have len : ds.length ≤ h := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq J.length)
  have num : (arcs A J keep).length ≤ h := by rw [arcs,List.length_map];exact len
  obtain ⟨good,cost⟩ := Seeded.solve I (ready q J) (k:=k) (by omega)
  obtain ⟨perm,ord,time⟩ := Sort.order_spec (sorted I d)
  rw [I.length] at time
  have c := choose q good I
  let a := Scatter.build I A.vertex ds
  refine ⟨⟨d,perm,ord,?_,?_⟩,?_⟩
  · intro x;unfold solve;dsimp only;rw [Slots.load];exact c.1 x
  · intro x y;unfold solve;dsimp only;rw [Slots.load];exact c.2 x y
  have v := Probe.partial_cost I (find A start a.out d) 2 5 (w:=fun x => (a.out x).length)
    (fun _ => Nat.le_refl _) (Nat.le_trans (Scatter.unique _ _ _ I.unique) len)
  have b := Scatter.cost (k:=k) (by omega : n ≤ 2^k) I A.vertex ds
  have s : z.work ≤ Seeded.fee n h k := Nat.le_trans cost
    (Nat.mul_le_mul_left _ (by omega))
  have t : a.work ≤ Scatter.fee n k h :=
    Nat.le_trans b (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _) _) _)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add s time) t) v) _) _) _

end Diameter.SignalForest
