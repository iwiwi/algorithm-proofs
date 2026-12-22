module
public import Reach.RootSearch

@[expose] public section

/-! The group of a root consists exactly of the component darts, with the traversal ranks as keys. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
variable {W : List Nat}
noncomputable section

def proper (p : Call) := !(decide (p.1 = p.2))
def record (T : Tree Nat) (k : Rank) (p : Call) : Circles.Row Call :=
  (owner T p.1,k p.1 p.2,p)
def records (E : Wave.Arcs) (T : Tree Nat) (k : Rank) :=
  (E.filter proper).map (record T k)
def circles (E : Wave.Arcs) (T : Tree Nat) (k : Rank) := Circles.build (records E T k)

def readNext (T : Tree Nat) (k : Rank) (D : Circles.Tables Call) (p : Call) :=
  Circles.query D (record T k p)

theorem proper_iff {p : Call} : p ∈ E.filter proper ↔ plain E p.1 p.2 := by
  simp [proper,plain,Wave.arc]

def Routes (A : State) (E : Wave.Arcs) (r : Nat) (k : Rank) (h : Call → Call) :=
  ∀ i : Pin A E r, ∃ j : Pin A E r, h i.val = j.val ∧ Chords.Next (Pin.num k) i j

namespace Input
variable (d : Input E W)
include d

theorem component (h : Root (visit E W) r) (k : Rank) :
    Circles.fiber (records E (owners (visit E W) E W) k) r
       (Pin.num k) (fun i : Pin (visit E W) E r => i.val) := by
  intro z
  rw [records,List.mem_map]
  constructor
  · rintro ⟨⟨x,m,rfl⟩,p⟩
    have a := proper_iff.mp m
    have u := (d.member h (d.first.source a.1)).mp p
    let i : Pin (visit E W) E r := ⟨x,u,d.first.closed h u a.1,a⟩
    exact ⟨i,Prod.ext p.symm rfl⟩
  rintro ⟨i,rfl⟩
  have m := i.property
  have q := (d.member h m.1.last).mpr m.1
  exact ⟨⟨i.val,proper_iff.mpr m.2.2,Prod.ext q rfl⟩,rfl⟩

theorem routes (h : Root (visit E W) r) (k : Rank) :
    let T := owners (visit E W) E W
    Routes (visit E W) E r k (readNext T k (circles E T k)) := by
  intro T i
  obtain ⟨j,a,b⟩ := Circles.next (d.component h k) i
  refine ⟨j,?_,b⟩
  have q : owner T i.val.1 = r := (d.member h i.property.1.last).mpr i.property.1
  unfold readNext record; rw [q]; exact a

end Input

end

end Reach.DF
