module

public import Diameter.CallChoice

@[expose] public section

/-!
# Reusing an envelope index within a consecutive bin

For each occupied slot store the first generating request. A read
returns its actual number as well as the prepared range index.
-/

namespace Diameter.Envelope

open Meter

structure Plan where
  bins : Nat
  ids : Nat
  slots : Nat
  home : Nat → Fin bins
  live : Nat → Bool
  norm : Nat → Nat → Int
  stamp : Nat → Nat → Nat → Meter Nat

namespace Plan

structure Slot where
  request : Nat
  index : Shared.Store

instance : Inhabited Slot := ⟨⟨0,.nil,.nil⟩⟩

structure Cache where
  marks : Array Nat
  slots : Array Slot
  deriving Inhabited

def Cache.fetch (c : Cache) (i : Nat) := (read c.slots (read c.marks i).out).out

variable {s : Shared} {r : SheetRows} {js : List Nat} {a : Plan}
  {B : Book} {D : Array Dictionary} {p : Patterns} {v : Nat → Nat → Int}
  {names c i : Nat}

def endpoints (js : List Nat) := (js.headD 0,js.getLast?.getD 0)

def marks (a : Plan) (js : List Nat) :=
  let e := endpoints js
  tabulate a.ids (a.stamp e.1 e.2)

def assigned (a : Plan) (js : List Nat) (i : Nat) :=
  (a.stamp (endpoints js).1 (endpoints js).2 i).out

def applies (a : Plan) (ms : Array Nat) (k : Nat) (i : Nat) :=
  a.live i && ((read ms i).out == k)

def handle (a : Plan) (s : Shared) (r : SheetRows) (js : List Nat) (ms : Array Nat)
    (k : Nat) : Meter Slot :=
  let h := (List.range a.ids).find? (a.applies ms k)
  let w := 2+6*a.ids
  match h with
  | none => ⟨default,w⟩
  | some i =>
    let t := SheetRows.make s r (a.norm i) js
    ⟨⟨i,t.out⟩,w+t.work+2⟩

def cache (a : Plan) (s : Shared) (r : SheetRows) (js : List Nat) : Meter Cache :=
  let m := a.marks js
  let b := tabulate a.slots (a.handle s r js m.out)
  ⟨⟨m.out,b.out⟩,4+2*js.length+m.work+b.work⟩

def Active (a : Plan) (i : Nat) := i < a.ids ∧ a.live i = true

structure Window (a : Plan) (s : Shared) (r : SheetRows) (v : Nat → Nat → Int)
    (js : List Nat) (c : Nat) : Prop where
  time : ∀ i, i < a.ids → (a.stamp (endpoints js).1 (endpoints js).2 i).work ≤ c
  fits : ∀ i, a.Active i → js ≠ [] → a.assigned js i < a.slots
  usable : ∀ i, a.Active i → SheetRows.Usable s r v js (a.norm i)
  flat : ∀ i j, a.Active i → a.Active j → a.assigned js i = a.assigned js j →
      ∀ x ∈ js, ∀ y ∈ js, a.norm i x - a.norm j x = a.norm i y - a.norm j y

variable (data : Shared.Tables s B D p names)
  (base : SheetRows.Base s B D p r v) (w : a.Window s r v js c)

theorem applies_iff (a : Plan) (js : List Nat) {i : Nat} (h : i < a.ids) (k : Nat) :
    a.applies (a.marks js).out k i = true ↔ a.live i = true ∧ a.assigned js i = k := by
  simp only [applies,marks,tabulate_read h,Bool.and_eq_true,beq_iff_eq,assigned]

theorem generated (a : Plan) {ms : Array Nat} {i k : Nat}
    (e : (List.range a.ids).find? (a.applies ms k) = some i) :
    a.Active i ∧ (read ms i).out = k := by
  have h := List.find?_some e
  simp only [applies,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨⟨List.mem_range.mp (List.mem_of_find?_eq_some e),h.1⟩,h.2⟩

include w

theorem fetch (hi : a.Active i) (ne : js ≠ []) :
    let t := (a.cache s r js).out.fetch i
    a.Active t.request ∧ a.assigned js t.request = a.assigned js i ∧
    t.index = (SheetRows.make s r (a.norm t.request) js).out := by
  have first : (read (a.marks js).out i).out = a.assigned js i := tabulate_read hi.1
  dsimp only [cache,Cache.fetch]
  rw [first,tabulate_read (w.fits i hi ne),handle]
  dsimp only
  cases e : (List.range a.ids).find? (a.applies (a.marks js).out (a.assigned js i)) with
  | none => exact ((List.find?_eq_none.mp e) i (List.mem_range.mpr hi.1)
      ((a.applies_iff _ hi.1 _).mpr ⟨hi.2,rfl⟩)).elim
  | some j =>
    have hit := (generated a e).1
    exact ⟨hit,((a.applies_iff _ hit.1 _).mp (List.find?_some e)).2,rfl⟩

include data base

theorem handle_work (ms : Array Nat) (k : Nat) :
    (a.handle s r js ms k).work ≤
      2+6*a.ids+(3+(20+s.buildRate names)*js.length)+2 := by
  rw [handle]
  dsimp only
  cases e : (List.range a.ids).find? (a.applies ms k) with
  | none => dsimp only;omega
  | some i =>
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (SheetRows.work base (w.usable _ (generated a e).1) data) _) _

def fixed (ids slots c : Nat) := 4+(1+(c+3)*ids)+1+(10+6*ids)*slots
def perRow (rate slots : Nat) := 2+(20+rate)*slots

theorem cache_work :
    (a.cache s r js).work ≤ fixed a.ids a.slots c + perRow (s.buildRate names) a.slots*js.length := by
  have m : (a.marks js).work ≤ 1+(c+3)*a.ids := tabulate_work w.time
  have t := tabulate_work (g:=a.handle s r js (a.marks js).out) (n:=a.slots)
    (fun k _ => handle_work data base w _ k)
  change 4+2*js.length+(a.marks js).work+
    (tabulate a.slots (a.handle s r js (a.marks js).out)).work ≤ _
  rw [show 2+6*a.ids+(3+(20+s.buildRate names)*js.length)+2+3 =
    (10+6*a.ids)+(20+s.buildRate names)*js.length by omega,
    Nat.add_mul,Nat.mul_right_comm _ js.length] at t
  unfold fixed perRow
  rw [Nat.add_mul 2]
  omega

end Plan
end Diameter.Envelope
