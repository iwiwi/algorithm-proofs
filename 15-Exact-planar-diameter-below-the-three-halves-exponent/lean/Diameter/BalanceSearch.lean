module

public import Diameter.Tour

@[expose] public section

namespace Diameter.Separator

open Planar.QCircuit PathOrder

variable {V D F : Type} {n h f k : Nat} {A : Layout V D} {face : D → F}
  {b : (A.mirror face).Tree} {a : A.Tree} {s d : D} {x : F} {z : View V D}
  {repr : F → D} {r : D → Nat} {T : Array Nat} {w : F → Nat}

def under (rev : D → D) (r : D → Nat) (repr : F → D) (d : D) (x : F) :=
  decide (r (rev d) < r (repr x) ∧ r (repr x) ≤ r d)

def eligible (rev : D → D) (z : View V D) (r : D → Nat) (T : Array Nat)
    (W : Nat) (d : D) :=
  let a := Buckets.interval T (r (rev d)) (r d)
  !z.chosen d && decide (r (rev d) < r d ∧ W ≤ 4*a ∧ W ≤ 4*(W-a))

structure Ranked (S : A.Sphere face n h f) (w : F → Nat) (b : (A.mirror face).Tree)
    (s : D) (repr : F → D) (r : D → Nat) (T : Array Nat) : Prop where
  root : face s = b.root
  sample : ∀ x, face (repr x) = x
  rank : r = PathOrder.rank b s
  data : ∀ i, i ≤ h → Buckets.series T i = S.faces.mass w (fun y => r (repr y) < i)

namespace Ranked

variable {S : A.Sphere face n h f} (u : Ranked S w b s repr r T)
include u

theorem below (nx : x ≠ b.root) (v : F) :
    under A.rev r repr (b.pick x) v = true ↔ b.Under x v := by
  rw [under,decide_eq_true_eq,u.rank]
  have eq := window S.mirror u.root nx (repr v)
  change _ ↔ b.Under x (face (repr v)) at eq
  rw [u.sample] at eq
  exact eq

theorem openSide (nx : x ≠ b.root) :
    r (A.rev (b.pick x)) < r (b.pick x) := by
  rw [u.rank]
  exact ((oriented S.mirror u.root _).mp (b.up_pick nx)).2

theorem weight (nx : x ≠ b.root) :
    Buckets.interval T (r (A.rev (b.pick x))) (r (b.pick x)) = S.faces.mass w (b.Under x) := by
  have cap : r (b.pick x) < h := by
    rw [u.rank]
    exact offset_small S.darts (full S.mirror b _ _)
  rw [Buckets.interval_spec S.faces u.data (Nat.le_of_lt (u.openSide nx)) cap]
  have eq : (fun v => r (A.rev (b.pick x)) < r (repr v) ∧ r (repr v) ≤ r (b.pick x)) =
      b.Under x := by
    funext v
    simpa only [under,decide_eq_true_eq] using propext (u.below nx v)
  rw [eq]

theorem eligible_iff (q : Layout.Pair a b) (view : Breadth a z) (d : D) :
    eligible A.rev z r T (S.faces.weight w) d = true ↔
    b.Up d ∧ Layout.Balanced S.faces w 4 (b.Under (face d)) := by
  have up : (!z.chosen d) = true ∧ r (A.rev d) < r d ↔ b.Up d := by
    rw [oriented S.mirror u.root,u.rank,Bool.not_eq_true',Bool.eq_false_iff]
    exact and_congr ((not_congr (view.mask d)).trans (q.rest d)) Iff.rfl
  have eq (hit : b.Up d) :
      Buckets.interval T (r (A.rev d)) (r d) = S.faces.mass w (b.Under (face d)) := by
    have a := u.weight hit.1
    rw [hit.2] at a
    exact a
  rw [eligible,Bool.and_eq_true,decide_eq_true_eq]
  have parts := S.faces.split_mass w (b.Under (face d))
  constructor
  · rintro ⟨live,lt,lo,hi⟩
    have hit := up.mp ⟨live,lt⟩
    rw [eq hit] at lo hi
    exact ⟨hit,lo,by omega⟩
  rintro ⟨hit,lo,hi⟩
  obtain ⟨live,lt⟩ := up.mpr hit
  rw [eq hit]
  exact ⟨live,lt,lo,by omega⟩

theorem good (q : Layout.Pair a b) (view : Breadth a z)
    (tri : A.Tri) (simple : A.Loopless) (pos : 0 < S.faces.weight w)
    (small : ∀ x, 4*w x ≤ S.faces.weight w) :
    let e := (Slots.pick S.darts (eligible A.rev z r T (S.faces.weight w)) s).out
    let p := color (under A.rev r repr e)
    Layout.Cycle a face p e ∧ Layout.Balanced S.faces w 4 p := by
  obtain ⟨x,nx,bal⟩ := Layout.middle S.toValid tri b S.faces w pos small
  let e := (Slots.pick S.darts (eligible A.rev z r T (S.faces.weight w)) s).out
  have h : eligible A.rev z r T (S.faces.weight w) e := by
    apply Slots.picked
    exact ⟨b.pick x,(u.eligible_iff q view _).mpr
      ⟨b.up_pick nx,by rw [show face (b.pick x) = x from b.origin x]; exact bal⟩⟩
  obtain ⟨up,cut⟩ := (u.eligible_iff q view e).mp h
  have eq : color (under A.rev r repr e) = b.Under (face e) := by
    funext v
    have q := u.below up.1 v
    rw [up.2] at q
    exact propext q
  change Layout.Cycle a face (color (under A.rev r repr e)) e ∧
    Layout.Balanced S.faces w 4 (color (under A.rev r repr e))
  rw [eq]
  exact ⟨⟨S.toValid,view.shallow,simple e,fun d => by
    have h := q.boundary S.toValid S.darts up.1 d
    rw [up.2] at h; exact h⟩,cut⟩

end Ranked
end Diameter.Separator
