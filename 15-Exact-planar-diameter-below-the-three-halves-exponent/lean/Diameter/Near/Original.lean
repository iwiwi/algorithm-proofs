module

public import Diameter.Near.Dictionary

@[expose] public section

/-!
# All directed distances across edges with arbitrary nonnegative costs
-/

namespace Diameter.Near

open Planar.QCircuit Planar.Credit Meter



open Analysis Multiple

variable {V D F : Type} {A : Layout V D} {face : D → F} {w : D → Int}
  {W M n h f B k : Nat} {δ : V → V → Int}
  (S : A.Sphere face n h f) (ok : A.Loopless) (d : D)
  (p : Padded A w M) (env : Environment B k W p.n p.h p.f n)

def endpoints (d : D) := (p.lift (A.End d),p.lift (A.vertex d))

def finish (x : Meter (Answers p.o.Point)) :=
  (extract (genuineIndex p S.vertices) S.darts (endpoints p) x).add 5

def unpad : Meter (Array Int) :=
  let J := genuineIndex p S.vertices
  letI := Enumeration.equal J
  letI : Inhabited p.o.Point := ⟨p.lift (A.vertex d)⟩
  let q := rows p.S p.tri p.ok p.d J env
  finish S p q

include env in
theorem finish_value (q : Meter (Answers p.o.Point)) (arcs : Power B h (E+5000))
    (a : Complete (genuineMetric p δ) q.out (neighbors p.o.original))
    (t : Power B (expense q) (lastBudget+50)) :
    let r := finish S p q
    (∀ i, Slots.atKey S.darts r.out i = δ (A.End i) (A.vertex i)) ∧
      Power B r.work (lastBudget+120) := by
  let J := genuineIndex p S.vertices
  have valid (i) : neighbors p.o.original (endpoints p i).1 (endpoints p i).2 :=
    ⟨w i,(p.keep.arcs _ _ _).mp ⟨i,rfl,rfl,rfl⟩⟩
  have fit : n*n ≤ 2^k := by
    apply Nat.le_of_lt
    apply env.space.fits (i:=3*E) _ (by decide)
    have := env.size.vertices.down env.num
    power_setup env.space.toBase
    closed_cost
  obtain ⟨x,c⟩ := extract_spec J S.darts (endpoints p) env.space.toBase arcs fit valid
    (xs:=q) a t
  refine ⟨fun i => ?_,?_⟩
  · have u := x i
    simp only [genuineMetric,endpoints,p.keep.left] at u
    exact u
  change Power B (5+(extract J S.darts (endpoints p) q).work) _
  power_setup env.space.toBase
  closed_cost

theorem unpad_spec (metric : Realizes (network A w) δ)
    (large : B^E ≤ p.h) (arcs : Power B h (E+5000)) :
    let r := unpad S d p env
    (∀ i, Slots.atKey S.darts r.out i = δ (A.End i) (A.vertex i)) ∧
      Power B r.work (lastBudget+120) := by
  let J := genuineIndex p S.vertices
  letI := Enumeration.equal J
  letI : Inhabited p.o.Point := ⟨p.lift (A.vertex d)⟩
  let q := rows p.S p.tri p.ok p.d J env
  have t := rows_spec p.S p.tri p.ok p.d J env p.exact (real p metric) p.marked large
  exact finish_value S p env q arcs t.1 t.2

variable (lo : ∀ e, 0 ≤ w e) (hi : ∀ e, w e ≤ (M : Int)) (e : Original B k W n h)

theorem padded :
    let q := Padded.make S ok d lo hi (e.pad S)
    Environment B k W q.out.n q.out.h q.out.f n ∧ B^E ≤ q.out.h ∧
      Power B q.work (E+300) := by
  let q := Padded.make S ok d lo hi (e.pad S)
  obtain ⟨u,v,x,c⟩ := Padded.spec S ok d lo hi (e.pad S)
  have inc := included q.out S.vertices
  have pos : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) (S.darts.key d).isLt
  power_setup e.space.toBase
  have := e.darts
  have := e.darts.down (numbers S).2
  have := e.grid
  have := e.upper
  refine ⟨⟨e.space,e.weight,⟨?_⟩,inc⟩,
    Nat.le_trans e.lower (Nat.le_trans inc (numbers q.out.S).1),?_⟩
  · apply Power.down _ (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add u v) x) 1)
    closed_cost
  apply Power.down _ (Nat.le_trans c (Padded.linear pos (Nat.le_refl _) (numbers S).2))
  closed_cost

def incident : Meter (Array Int) :=
  let q := Padded.make S ok d lo hi (e.pad S)
  (unpad S d q.out (padded S ok d lo hi e).1).add (q.work+10)

theorem add_fee (b : Base B k) (v : Nat) (c : Power B v (E+300)) (q : Meter (Array Int))
    (a : ∀ i, Slots.atKey S.darts q.out i = δ (A.End i) (A.vertex i))
    (t : Power B q.work (lastBudget+120)) :
    let t := q.add (v+10)
    (∀ i, Slots.atKey S.darts t.out i = δ (A.End i) (A.vertex i)) ∧
      Power B t.work (lastBudget+150) := by
  refine ⟨a,?_⟩
  change Power B (v+10+q.work) _
  power_setup b
  closed_cost

theorem incident_spec (metric : Realizes (network A w) δ) :
    let t := incident S ok d lo hi e
    (∀ i, Slots.atKey S.darts t.out i = δ (A.End i) (A.vertex i)) ∧
      Power B t.work (lastBudget+150) := by
  let z := Padded.make S ok d lo hi (e.pad S)
  have r := padded S ok d lo hi e
  have g := unpad_spec S d z.out r.1 metric r.2.1 (e.darts.lift e.space.two (by decide))
  exact add_fee S e.space.toBase z.work r.2.2 (unpad S d z.out r.1) g.1 g.2

end Diameter.Near
