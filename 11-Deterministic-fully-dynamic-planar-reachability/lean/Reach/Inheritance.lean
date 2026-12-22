module
public import Reach.Panels

@[expose] public section

/-! A parent face avoiding all old stops follows the unchanged
successor of a single child and is one of its hidden faces. -/
namespace Reach.Tape
open Flux Words Ribbons

variable {E F : Type} [DecidableEq F]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
    {L : List E} {R : Panel p d r L} {C : Bool → Panel p d r L}

namespace Union
variable (z : Union R C)
include z

theorem joinMate : ∃ m, Surgery p r R.area (oldSet C) R.keep
    (mergedPins C) (hopBoth C) (arcBoth C) m := by
  have hit (x : DoublePins C) : imageOf (mergedPins C) (move R.keep (mergedPins C x)) := by
    have t := z.joint.inside x
    cases bit : R.keep (mergedPins C x).1
    · exact ⟨x,by simp [move,bit]⟩
    apply (z.joint.labels _).mpr
    rw [move,ite_eq_left bit]
    exact ⟨R.endpoint bit,t.2⟩
  exact ⟨fun x => Classical.choose (hit x),z.joint,z.oldArc,z.includeEdge,
    fun x t e => z.enlarge ((C x.1).arc_live x.2 t e),
    fun x => Classical.choose_spec (hit x)⟩

variable {m : DoublePins C → DoublePins C} (g : Surgery p r R.area (oldSet C) R.keep
    (mergedPins C) (hopBoth C) (arcBoth C) m)

def face (R : Panel p d r L) (C : Bool → Panel p d r L) (m : DoublePins C → DoublePins C) :=
  anchor (relabel d R.page.index) (mergedPins C ∘ m)

variable {j : F} (miss : ¬imageOf (face R C m) j)
include g miss

theorem quiet {x : Dart E} (h : x ∈ R.page.rings j) : oldSet C x.1 = true := by
  obtain ⟨a,b⟩ := ((R.page.visits.visits j).2 x).mp h
  cases eq : oldSet C x.1
  · obtain ⟨u,y⟩ := (g.image _).mpr ((z.joint.labels _).mpr ⟨a,eq⟩)
    exact False.elim (miss ⟨u,(congrArg (site _) y).trans b⟩)
  · rfl

theorem single {i : Bool} {x : Dart E}
    (ring : Ring (spin r R.keep) x (R.page.rings j)) (h : (C i).live x) :
    ∀ t, t ∈ R.page.rings j → (C i).live t := by
  intro t e
  induction ring.mem.mp e with
  | nil => exact h
  | @step b c path eq ih =>
    specialize ih (ring.mem.mpr path)
    have bit := z.quiet g miss (ring.mem.mpr path)
    have on := (z.localBit ih).symm.trans bit
    have same : spin r R.keep b = spin r (C i).keep b := by
      simp [spin,move,z.includeEdge _ bit,on]
    rw [← eq,same]
    exact (C i).page.region.invariant b ih

variable [DecidableEq E]

theorem inherited :
    R.words j = [] ∨ ∃ i w, w ∈ (C i).rest ∧ (R.words j).Perm w := by
  rcases R.page.visits.order j with e|⟨x,ring⟩
  · exact .inl (by simp [Panel.words,Survey.words,e,read])
  right
  change Ring (spin r R.keep) x (R.page.rings j) at ring
  obtain ⟨i,h⟩ := (z.all _).mp (((R.page.visits.visits j).2 x).mp ring.start).1
  have stay := z.single g miss ring (i := i) h
  have bit (t) (b : t ∈ R.page.rings j) : (C i).keep t.1 = true :=
    (z.localBit (stay t b)).symm.trans (z.quiet g miss b)
  have same (t) (b : t ∈ R.page.rings j) : R.keep t.1 = (C i).keep t.1 :=
    (z.includeEdge _ (z.quiet g miss b)).trans (bit t b).symm
  have child : Ring (spin r (C i).keep) x (R.page.rings j) :=
    ⟨ring.line.replace (fun t b => by simp [spin,move,same t b]),ring.start,ring.once⟩
  let y := site (relabel d (C i).page.index) x
  have vis := (C i).page.region.visits (j := y) ⟨h,rfl⟩ child
  have hide : ¬imageOf (C i).tag y := by
    rintro ⟨v,e⟩
    have inc := (vis.2 ((C i).port v)).mpr ⟨(C i).active v,e⟩
    have bad := (bit _ inc).symm.trans ((C i).cut v)
    contradiction
  have m := (C i).page.choice.hidden y hide
  refine ⟨i,(C i).words y,List.mem_map.mpr ⟨y,m,rfl⟩,?_⟩
  change (read R.keep (R.page.rings j)).Perm (read (C i).keep ((C i).page.rings y))
  rw [read_eq same]
  exact read_perm (visits_perm vis ((C i).page.visits.visits y)) _

end Union
end Reach.Tape
