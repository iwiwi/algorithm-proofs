module

public import Diameter.Signed.Output

@[expose] public section

/-!
# A bounded-size branch with explicit prices and distance columns
-/

namespace Diameter.Signed

open Planar.QCircuit Planar.Credit Meter

open Price Analysis Multiple

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f k B W M : Nat}
  {w : Y → Int} {x y : X} {c : Int} {H : Graph X} {δ : X → X → Int}

open Seeded

def slowPrice (A : Layout X Y) (I : Index X n) (J : Index Y h) (w : Y → Int) :=
  let r := plain I (Direct.arcs A J w) n
  (Slots.store I (atVertex I r.out)).add (r.work+3*h+5)

def slowFee (n h k : Nat) := plainFee k n h+3*h+5+(2+(k+1+4)*n)

theorem slow_spec (I : Index X n) (J : Index Y h) (cap : n ≤ 2^k)
    (safe : Safe (network A w)) :
    let z := slowPrice A I J w
    Feasible (network A w) (Slots.atKey I z.out) ∧ z.work ≤ slowFee n h k := by
  let es := Direct.arcs A J w
  have len : es.length = h := (List.length_map _).trans J.length
  have a : net es = network A w := Direct.presentation J
  rw [←a] at safe
  obtain ⟨p,c⟩ := plain_spec I cap safe (vs:=I.list) (fun _ _ _ _ => ⟨I.all _,I.all _⟩)
    (Nat.le_of_eq I.length)
  rw [a] at p
  rw [len] at c
  have v : Slots.atKey I (Slots.store I (atVertex I (plain I es n).out)).out =
      price I (plain I es n).out := funext (Slots.load I _)
  refine ⟨?_,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right c _) _)
    (Slots.cost _ (fun _ => read_fee cap ..))⟩
  rw [←v] at p
  exact p

def oneRow (I : Index X n) (es : List (Edge X)) (p : X → Int) (k : Nat) (x : X) :=
  let a := toward I es x k
  (highest (fun y => ⟨Seeded.read I a.out y-p y,3⟩) I.list).add (a.work+n+3)

def oneFee (n h k : Nat) := Seeded.cost n h k+n+3+4*n

theorem row_spec (I : Index X n) (J : Index Y h) (p : X → Int) (x : X)
    (pos : ∀ d, 0 ≤ w d) (metric : Realizes (network A w) δ) :
    let r := oneRow I (backwards (Direct.arcs A J w)) p (depth (n+h)) x
    (∀ z, z ≤ r.out ↔ ∃ y, z ≤ δ x y-p y) ∧ r.work ≤ oneFee n h (depth (n+h)) := by
  let es := backwards (Direct.arcs A J w)
  have a : net es = rev (network A w) := by unfold es;rw [Seeded.flip,Direct.presentation]
  have len : es.length = h := (List.length_map _).trans ((List.length_map _).trans J.length)
  have q (y) : Shortest (net es) y x (δ x y) := by
    rw [a]
    exact (metric x y).rev
  let r := toward I es x (depth (n+h))
  obtain ⟨d,c⟩ := toward_spec I x (es:=es) (k:=depth (n+h))
    (by rw [a];rintro _ _ _ ⟨e,_,_,rfl⟩;exact pos e)
    (fun y => ⟨_,(q y).1⟩) (by rw [len];exact depth_lt _)
  rw [len] at c
  have t (y : X) : Seeded.read I r.out y = δ x y := (d y).agree (q y)
  have ne := List.ne_nil_of_mem (I.all x)
  refine ⟨fun z => ?_,Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right c _) _) ?_⟩
  · refine (highest_spec (fun y => ⟨Seeded.read I r.out y-p y,3⟩) z ne).trans ?_
    simp only [I.all,t,true_and]
  exact Nat.le_trans (highest_work ne (g:=fun y => ⟨Seeded.read I r.out y-p y,3⟩)
    (d:=3) (fun _ _ => Nat.le_refl _)) (Nat.le_of_eq (congrArg (4*·) I.length))

def direct (A : Layout X Y) (I : Index X n) (J : Index Y h) (w : Y → Int) (p : X → Int) :
    Meter (X → Int) :=
  let es := backwards (Direct.arcs A J w)
  let q := Slots.store I (oneRow I es p (depth (n+h)))
  ⟨Slots.atKey I q.out,q.work+6*h+5⟩

def directFee (n h : Nat) := 2+(oneFee n h (depth (n+h))+4)*n+6*h+5

theorem direct_spec (I : Index X n) (J : Index Y h) (p : X → Int)
    (pos : ∀ d, 0 ≤ w d) (metric : Realizes (network A w) δ) :
    let r := direct A I J w p
    Profile δ p r.out ∧ r.work ≤ directFee n h := by
  refine ⟨fun x z => ?_,Nat.add_le_add_right (Nat.add_le_add_right
    (Slots.cost _ (fun x => (row_spec I J p x pos metric).2)) _) _⟩
  simp only [direct,Slots.load]
  exact (row_spec I J p x pos metric).1 z

end Diameter.Signed
