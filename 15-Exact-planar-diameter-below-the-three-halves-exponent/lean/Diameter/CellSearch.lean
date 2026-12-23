module

public import Diameter.Batch

@[expose] public section

/-!
# One call to a grouped cell index

Only the target, the count, the stored scalar shifts, the prepared
indices and the test records are read during a call. No row of the
underlying distance matrix is accessed outside the metered services.
-/

namespace Diameter.Envelope

open Trial

inductive Slices (s : Shared) (book : Book) (dict : Array Dictionary)
    (p : Patterns) (a : Trial) : List Slice → Nat → Prop
  | nil : Slices s book dict p a [] 0
  | cons {z zs xs k} (serve : Slice.Serves s book dict p a z k xs)
      (tail : Slices s book dict p a zs z.low) : Slices s book dict p a (z::zs) k

variable {s : Shared} {book : Book} {dict : Array Dictionary} {p : Patterns}
  {a : Trial} {zs : List Slice} {qs : List Question} {k names : Nat}

theorem Slices.valid (data : Shared.Tables s book dict p names)
    (slices : Slices s book dict p a zs k) (allowed : ∀ q ∈ qs, p.valid q) :
    Grouped.Valid (Slice.query s (a.target+a.pad)) (a.pass p) (tests qs)
      (2+s.cost a.count) (zs.map Slice.group) k := by
  induction slices with
  | nil => exact .nil
  | cons serv _ ih =>
    refine .cons serv.limits.1 ?_ ih
    intro q mem j l u
    have valid : Shared.accepts p q := by
      rcases List.mem_cons.mp mem with e|m
      · subst q; trivial
      obtain ⟨x,b,rfl⟩ := List.mem_map.mp m
      exact allowed _ b
    exact Slice.query_spec data serv valid l u

/-- A concrete invocation. The two list conversions are charged here. -/
def call (s : Shared) (threshold : Int) (count : Nat) (zs : List Slice)
    (qs : List Question) : Meter Nat :=
  (Grouped.scan (Slice.query s threshold) count (zs.map Slice.group)
    (tests qs)).add (1+zs.length+qs.length)

/-- The test for a witness and the rightmost property use zero for
failure and j+1 to encode rank j. -/
def Answer (a : Trial) (p : Patterns) (qs : List Question) (out : Nat) :=
  out ≤ a.count ∧
  (∀ j, out = j+1 → a.Good p qs j) ∧
  (∀ j, a.Good p qs j → j < out)

def charge (s : Shared) (count groups tests : Nat) :=
  2 + groups + tests + (3+s.cost count)*groups + (4+s.cost count)*(tests+1)

/-- The main scan for one list in the cell. This keeps the costs of
index construction separate from the cost per invocation. -/
theorem call_spec (data : Shared.Tables s book dict p names)
    (slices : Slices s book dict p a zs a.count)
    (allowed : ∀ q ∈ qs, p.valid q) (ord : a.Ordered s.width) (seq : qs.Pairwise precedes) :
    let z := call s (a.target+a.pad) a.count zs qs
    Answer a p qs z.out ∧ z.work ≤ charge s a.count zs.length qs.length := by
  have valid := slices.valid data allowed
  have seq' := test_order ord qs p (fun x m => (data.width _ (allowed x m).1).2) seq
  obtain ⟨⟨le,hit,best⟩,work⟩ := Grouped.scan_correct valid seq'
  refine ⟨⟨le,fun j e => (a.good_iff _ _ _).mpr (hit j e),
      fun j h => best j h.1 ((a.good_iff _ _ _).mp h)⟩,?_⟩
  simp only [call,Meter.add_work,charge]
  simp only [List.length_map, tests,List.length_cons] at work
  rw [show 2+s.cost a.count+1 = 3+s.cost a.count by omega,
    show 2+s.cost a.count+2 = 4+s.cost a.count by omega] at work
  unfold tests
  omega

theorem Answer.found {z : Nat} (h : Answer a p qs z) :
    z ≠ 0 ↔ ∃ j, a.Good p qs j := by
  constructor
  · intro hit
    cases z with
    | zero => contradiction
    | succ j => exact ⟨j,h.2.1 j rfl⟩
  rintro ⟨j,good⟩
  have := h.2.2 _ good
  omega

end Diameter.Envelope
