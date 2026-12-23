module

public import Diameter.OptionSlots

@[expose] public section

/-!
# Assigning a ranked row to each of its normalizations

Lists in different bins are disjoint. The linear part of the cost of
the range structures is consequently paid once per slot per rank.
-/

namespace Diameter.Envelope.Plan

open Meter Planar.Credit
open Planar.QCircuit (total_bound total_map)

variable {s : Shared} {r : SheetRows} {a : Plan} {B : Book} {D : Array Dictionary}
  {p : Patterns} {v : Nat → Nat → Int} {names c i k : Nat}

def distribute (a : Plan) (n : Nat) :=
  Scatter.build (Planar.QCircuit.Index.fin a.bins) a.home (List.range n)

def bin (a : Plan) (n : Nat) (y : Fin a.bins) :=
  (List.range n).filter fun j => decide (a.home j = y)

theorem bin_eq (a : Plan) (n : Nat) (y : Fin a.bins) :
    (a.distribute n).out y = a.bin n y := Scatter.atKey ..

theorem bin_mem {n j : Nat} {y : Fin a.bins} : j ∈ a.bin n y ↔ j < n ∧ a.home j = y := by
  simp [bin]

theorem bin_sub (a : Plan) (n : Nat) (y : Fin a.bins) :
    (a.bin n y).Sublist (List.range n) := List.filter_sublist

def compile (a : Plan) (s : Shared) (r : SheetRows) : Meter (Fin a.bins → Cache) :=
  let I := Planar.QCircuit.Index.fin a.bins
  let t := a.distribute r.count
  let l := Slots.store I fun y => a.cache s r (t.out y)
  ⟨Slots.atKey I l.out,t.work+l.work+2*r.count+5⟩

theorem load (a : Plan) (s : Shared) (r : SheetRows) (y : Fin a.bins) :
    (a.compile s r).out y = (a.cache s r (a.bin r.count y)).out := by
  dsimp only [compile];rw [Slots.load,bin_eq]

structure Complete (a : Plan) (s : Shared) (r : SheetRows) (v : Nat → Nat → Int) (c : Nat) :
    Prop where
  each : ∀ y, a.Window s r v (a.bin r.count y) c

def fee (n bins ids slots k c rate : Nat) :=
  Scatter.fee bins k n+(2+(fixed ids slots c+4)*bins+perRow rate slots*n)+2*n+5

variable (ok : a.Complete s r v c)
include ok

theorem work (data : Shared.Tables s B D p names)
    (base : SheetRows.Base s B D p r v) (cap : a.bins ≤ 2^k) :
    (a.compile s r).work ≤ fee r.count a.bins a.ids a.slots k c (s.buildRate names) := by
  let I := Planar.QCircuit.Index.fin a.bins
  let b := (a.distribute r.count).out
  have n : total (fun j => (b j).length) I.list ≤ r.count := by
    simpa only [List.length_range,b,distribute,I] using Scatter.unique I a.home (List.range r.count) I.unique
  have dis := Scatter.cost cap I a.home (List.range r.count)
  rw [List.length_range] at dis
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add dis
  have z := total_le I.list (fun y => (a.cache s r (b y)).work)
    (fun y => fixed a.ids a.slots c + perRow (s.buildRate names) a.slots * (b y).length)
    (fun y _ => by unfold b;rw [bin_eq];exact cache_work data base (ok.each y))
  rw [total_add,total_const,I.length,total_scale] at z
  have t := Nat.mul_le_mul_left (perRow (s.buildRate names) a.slots) n
  change a.bins+1+(1+3*I.list.length+total (fun y => (a.cache s r (b y)).work) I.list) ≤ _
  rw [I.length,Nat.add_mul]
  omega

structure Request where
  group : Nat
  id : Nat
  shift : Int

def choose (a : Plan) (lib : Fin a.bins → Cache) (offer : Nat → Meter Request)
    (j : Nat) : Meter Choice :=
  let u := offer j
  let e := (lib (a.home j)).fetch u.out.id
  ⟨⟨u.out.group,e.index,u.out.shift+a.norm u.out.id j-a.norm e.request j⟩,u.work+24⟩

structure Offered (a : Plan) (n : Nat) (score : Nat → Int) (offer : Nat → Meter Request)
    (G d : Nat) : Prop where
  price : ∀ j, j < n → (offer j).work ≤ d
  bound : ∀ j, j < n → (offer j).out.group < G
  active : ∀ j, j < n → a.Active (offer j).out.id
  exact : ∀ j, j < n → score j = a.norm (offer j).out.id j + (offer j).out.shift
  mono : ∀ i j, i ≤ j → j < n → (offer i).out.group ≤ (offer j).out.group
  same : ∀ i j, i ≤ j → j < n → (offer i).out.group = (offer j).out.group →
    a.home i = a.home j ∧ (offer i).out = (offer j).out

theorem choices {G d : Nat} {offer : Nat → Meter Request} {score : Nat → Int}
    (q : a.Offered r.count score offer G d) :
    Choice.Valid s B D p r v score (a.choose (a.compile s r).out offer) G (d+24) where
  cost j h := Nat.add_le_add_right (q.price j h) _
  bound := q.bound
  mono := q.mono
  ready j h := by
    let js := a.bin r.count (a.home j)
    let t := ((a.cache s r js).out.fetch (offer j).out.id)
    have win := ok.each (a.home j)
    have hj : j ∈ js := bin_mem.mpr ⟨h,rfl⟩
    have lit := q.active _ h
    obtain ⟨valid,same,atSlot⟩ := fetch win lit (List.ne_nil_of_mem hj)
    dsimp only [choose]
    rw [load]
    refine ⟨js,a.norm t.request,win.usable _ valid,atSlot,?_⟩
    intro i le eq
    obtain ⟨home,e⟩ := q.same i j le h eq
    have hi : i ∈ js := bin_mem.mpr ⟨Nat.lt_of_le_of_lt le h,home⟩
    refine ⟨hi,?_⟩
    rw [q.exact i (Nat.lt_of_le_of_lt le h),e]
    have u := win.flat _ _ valid lit same i hi j hj
    unfold t js at *
    omega

end Diameter.Envelope.Plan
