module
public import Reach.RailTransmit

@[expose] public section

/-! Separate the untouched directed arcs from the last writes. A query may be included for endpoint promotion without affecting any direction. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}

def struck (L : List Cmd) (e : DF.Call) := ∃ u ∈ L, affects u e
def still (A : Arcs) (L : List Cmd) : Rel Nat :=
  fun x y => (x,y) ∈ A ∧ ¬ struck L (x,y)
def extra (L : List Cmd) := (collect L).2
def mention (L : List Cmd) (x : Nat) := ∃ u ∈ L, x = u.2.1 ∨ x = u.2.2
def Valid (g : Source) (L : List Cmd) := ∀ u ∈ L, u.2.1 < g.n ∧ u.2.2 < g.n

theorem struck_cons : struck (u::L) e ↔ affects u e ∨ struck L e := by
  simp [struck,or_and_right,exists_or]

theorem separate (A L) :
    target A L = add (still A L) (Wave.arc (extra L)) := by
  funext x y; apply propext
  simp only [add,still,Wave.arc,extra,collect_live]
  induction L with
  | nil => simp [start_live,struck,liveAt]
  | cons u L ih =>
    rw [struck_cons,target,List.cons_append,liveAt,liveAt]
    unfold target at ih
    rw [ih]
    split <;> grind

theorem ignore_read (s : u.1 = 3) : target A (u::L) = target A L := by
  funext x y
  rw [target,List.cons_append,liveAt,ite_eq_right (fun m => m.1 s)]
  rfl

theorem extra_touched (m : Wave.arc (extra L) x y) :
    mention L x ∧ mention L y := by
  obtain ⟨u,h,_,e⟩ := (seen_collect L _).mp (collect_marked (x,y) m)
  exact ⟨⟨u,h,.inl (congrArg Prod.fst e.symm)⟩,⟨u,h,.inr (congrArg Prod.snd e.symm)⟩⟩

theorem extra_length (L) : (extra L).length ≤ L.length := by
  induction L using Word.backInd with
  | nil => exact Nat.le_refl _
  | append_singleton p q ih =>
    unfold extra at *
    rw [collect_snoc,entry,List.length_append,List.length_cons,List.length_nil]
    split
    · omega
    split
    · omega
    split <;> simp only [List.length_cons] <;> omega

theorem Valid.lt (t : Valid g L) (m : mention L x) : x < g.n := by
  obtain ⟨u,l,rfl|rfl⟩ := m
  · exact (t _ l).1
  exact (t _ l).2

theorem typed (g : Source) (H : List (Model.Op g.n)) : Valid g (H.map showOp) := by
  intro u m
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp m
  exact ⟨o.a.isLt,o.b.isLt⟩

end
end Reach.Poll
