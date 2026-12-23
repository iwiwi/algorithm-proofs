module

public import Diameter.SignalEdit

@[expose] public section

/-!
# Simultaneous intervals for all comparisons on short edges
-/

namespace Diameter.Probe

open Planar.QCircuit Planar.Credit TimeLine Rope Cuts

variable {V D F : Type} {A : Layout V D} {face : D → F} {P W n h f m b k : Nat}
  {w : D → Int} {L : A.Listing face m} {q : Nat → V → Int} {p : Placement b m}

def edits (J : Index D h) (xs : List (Span D)) (p : Placement b m) (pos : 0 < b) (W : Nat) :
    Meter (D → List Edit) :=
  let t := Scatter.build J Span.data xs
  let a := Slots.store J (fun d => steps p pos W (t.out d))
  ⟨Slots.atKey J a.out,t.work+a.work+2⟩

def make (A : Layout V D) (I : Index V n) (J : Index D h)
    (w : D → Int) (L : A.Listing face m) (p : Placement b m) (pos : 0 < b) (P W k : Nat) :=
  letI := Enumeration.equal J
  let a := stack A I J w L P W k (2*W)
  (edits J a.out p pos W).add (a.work+3)

def editCost (h a k : Nat) := Scatter.fee h k a + (2+7*h+(2+(4+8*k))*a)+2

def size (h m k W : Nat) := limit h m k * (2*W) + h

def bill (n h m k W : Nat) :=
  (1+(fee n h m k+limit h m k+5)*(2*W)+3)+editCost h (limit h m k*(2*W)) k

theorem partial_cost {X Z : Type} (I : Index X n) (g : X → Meter Z) (a t : Nat)
    {w : X → Nat} (h : ∀ x, (g x).work ≤ a+t*w x) {u : Nat}
    (total : Planar.Credit.total w I.list ≤ u) :
    (Slots.store I g).work ≤ 2+(a+4)*n+t*u := by
  have e := total_le I.list (fun x => (g x).work) (fun x => a+t*w x) (fun x _ => h x)
  rw [total_add,total_scale,total_const,I.length] at e
  have := Nat.mul_le_mul_left t total
  simp only [Slots.store,Meter.add_work,Meter.array,I.length,Nat.add_mul]
  omega

theorem editBill (J : Index D h) (xs : List (Span D)) (p : Placement b m) (pos : 0 < b)
    (W : Nat) (cap : h ≤ 2^k) (small : b < 2^k) {l : Nat} (len : xs.length ≤ l) :
    (edits J xs p pos W).work ≤ editCost h l k := by
  let a := (Scatter.build J Span.data xs).out
  have t := Scatter.unique J Span.data xs J.unique
  have v := partial_cost J (fun d => steps p pos W (a d)) 3 (2+(4+8*k))
    (w:=fun d => (a d).length)
    (fun d => by have := steps_work (p:=p) pos W (a d) small;omega) (Nat.le_trans t len)
  have c := Scatter.cost cap J Span.data xs
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.le_trans c
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ len) _) _) _)) v) _

theorem editLength (J : Index D h) (xs : List (Span D)) (p : Placement b m)
    (pos : 0 < b) (W : Nat) :
    total (fun d => ((edits J xs p pos W).out d).length) J.list ≤ xs.length+h := by
  have t := Scatter.unique J Span.data xs J.unique
  simp only [edits,Slots.load,steps_length,total_add,total_const,J.length,Nat.one_mul]
  exact Nat.add_le_add_right t _

def Fits (b W : Nat) (xs : List Edit) :=
  ∀ e ∈ xs, e.hi ≤ b ∧ e.delta.natAbs ≤ W

theorem bounded (J : Index D h) (xs : List (Span D)) (p : Placement b m)
    (pos : 0 < b) (W : Nat) (d : D) :
    Fits b (W+1) ((edits J xs p pos W).out d) := by
  simp only [edits,Slots.load,steps]
  intro e h
  rcases List.mem_cons.mp h with rfl|m
  · simp
  obtain ⟨s,_,rfl⟩ := (Meter.batch_mem _).mp m
  exact ⟨(compact_spec (p:=p) pos s (depth_lt b)).2.1,
    show (1 : Int).natAbs ≤ W+1 by omega⟩

structure Intervals (A : Layout V D) (J : Index D h) (p : Placement b m)
    (q : Nat → V → Int) (W k : Nat) (z : D → List Edit) : Prop where
  size : total (fun d => (z d).length) J.list ≤ Probe.size h m k W
  small : ∀ d, Fits b (W+1) (z d)
  exact : ∀ d i, let v := q (p.put i).val (A.vertex d) - q (p.put i).val (A.End d)
    v.natAbs ≤ W → amount (z d) i.val = v

theorem make_spec (S : A.Sphere face n h f) (lo : ∀ e, 0 ≤ w e) (hi : ∀ e, w e ≤ (P : Int))
    (δ : ∀ i, i < m → ∀ x, Shortest (Multiple.network A w) (L.point i) x (q i x))
    (count : 0 < m) (cap : n+h+m ≤ 2^k) (room : h+(h+h+(h+h))+m*2 < 2^k)
    (p : Placement b m) (pos : 0 < b) (small : b < 2^k) (W : Nat) :
    let z := make A S.vertices S.darts w L p pos P W k
    Intervals A S.darts p q W k z.out ∧ z.work ≤ bill n h m k W := by
  letI := Enumeration.equal S.darts
  let a := stack A S.vertices S.darts w L P W k (2*W)
  obtain ⟨w1,num,good⟩ := stack_spec S lo hi δ count cap room W (2*W)
  refine ⟨⟨Nat.le_trans (editLength S.darts a.out p pos W) (Nat.add_le_add_right num _),
    bounded S.darts a.out p pos W,?_⟩,Nat.add_le_add (Nat.add_le_add_right w1 _)
      (editBill _ _ _ _ _ (by omega) small num)⟩
  intro d i bound
  simp only [make,Meter.add_out,edits,Slots.load,Scatter.atKey]
  rw [steps_values,good _ (p.put i).isLt]
  omega

end Diameter.Probe
