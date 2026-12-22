module
public import Reach.OffDiagonal

@[expose] public section

/-! Fixed interfaces and the exact merge equation for an arbitrary node of the interval tree. -/
namespace Reach.Snapshot
open Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}

def incident (K : List (Key n)) := atList (keyPins n) K

def rimOf (L K U : List (Key n)) := exposed (keyPins n) L K U

def terminals (H : List (Op n)) (L K U : List (Key n)) :=
  rimOf L K U ⋓ named H

def summary (H : List (Op n)) (L K U : List (Key n)) :=
  signature (remains (raw K) H) (terminals H L K U)

theorem remains_closed (H : List (Op n)) (K : List (Key n)) :
    closedOn (remains (raw K) H) (incident K) :=
  fun _ _ e => ⟨⟨_,e.1,.inl rfl⟩,⟨_,e.1,.inr rfl⟩⟩

theorem remains_split (H : List (Op n)) (K W : List (Key n)) :
    remains (raw (K++W)) H = add (remains (raw K) H) (remains (raw W) H) := by
  funext x y; apply propext
  simp only [raw_join,remains,add,or_and_right]

theorem incident_append : incident (K++W) x ↔ incident K x ∨ incident W x := at_append

theorem terminals_iff :
    terminals H L K U x ↔ (incident K x ∧ (incident L x ∨ incident U x)) ∨ named H x :=
  or_congr (and_congr Iff.rfl incident_append) Iff.rfl

theorem merge_intervals (H : List (Op n)) (L K W U : List (Key n)) :
    summary H L (K++W) U =
    signature (add (summary H L K (W++U)) (summary H (L++K) W U))
      (terminals H L (K++W) U) := by
  let F := mux (remains (raw K) H) (remains (raw W) H)
  let A := mux (incident K) (incident W)
  let B := mux (terminals H L K (W++U)) (terminals H (L++K) W U)
  let P := terminals H L (K++W) U
  have s (i) : closedOn (F i) (A i) := by cases i <;> exact remains_closed _ _
  have sep (i) (x) : A i x → A (!i) x → B i x := by
    cases i <;> simp [A,B,mux,terminals_iff,incident_append] <;> grind
  have keep (i) (x) : A i x → P x → B i x := by
    cases i <;> simp [A,P,B,mux,terminals_iff,incident_append] <;> grind
  have other (i) (x) : A i x → B (!i) x → B i x := by
    cases i <;> simp [A,B,mux,terminals_iff,incident_append] <;> grind
  funext x y; apply propext
  unfold summary signature
  rw [remains_split]
  by_cases t : P x ∧ P y
  · have eq := compress_pair (F:=F) s sep keep other t.1 t.2
    rw [join_pair,join_pair] at eq
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl eq))
  exact ⟨fun p => (t ⟨p.2.1,p.2.2.1⟩).elim,fun p => (t ⟨p.2.1,p.2.2.1⟩).elim⟩

theorem top_answer (h : sequence G L) (a : named H x) (b : named H y) :
    Path (current G H) x y ↔
      Path (add (summary H [] L []) (signature (extra H) (named H))) x y := by
  rw [←walk_current,←raw_base h]
  let F := mux (remains (raw L) H) (extra H)
  let A := mux (fun _ => True) (named H)
  let B := mux (terminals H [] L []) (named H)
  have s (i) : closedOn (F i) (A i) := by
    cases i
    · exact fun _ _ _ => ⟨trivial,trivial⟩
    exact fun _ _ => extra_named
  have eq : terminals H [] L [] = named H := by
    funext v; apply propext
    simp [terminals_iff,incident,atList]
  have t (i) : B i = named H := by cases i; exact eq; rfl
  have sep (i) (v) : A i v → A (!i) v → B i v := by
    rw [t]
    cases i <;> simp [A,mux]
  have k := compress_pair (F:=F) s sep (fun i _ _ h => (t i).symm ▸ h)
    (fun i v _ g => by rw [t] at *; exact g) a b
  rw [join_pair,join_pair] at k
  exact k

end Reach.Snapshot
