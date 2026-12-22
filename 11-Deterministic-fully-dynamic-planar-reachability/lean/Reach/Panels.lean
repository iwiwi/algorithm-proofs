module
public import Reach.Strips

@[expose] public section

/-! A physical binary merge. Each child owns a disjoint vertex set,
and the parent takes their union as an induced subgraph. -/
namespace Reach.Tape
open Flux Words Ribbons
variable {E F : Type} [DecidableEq F]

structure Panel (p : Ends Nat E) (d : Ends F E) (r : Dart E → Dart E) (L : List E) where
  area : Signal Nat
  X : Type
  port : X → Dart E
  page : Survey p d r L area (internal p area) port

variable {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
    {L : List E} {R : Panel p d r L} {C : Bool → Panel p d r L}

namespace Panel
variable (R)
def keep := internal p R.area
def live (x : Dart E) := R.area (site p x) = true
def home := anchor p R.port
def tag := R.page.tag
def term := imageOf R.home
def words := R.page.words
def rest := R.page.extra.map R.words
def openSet (x : Nat) := R.area x = true
def edges := L.filter R.keep
def record := R.page.record

theorem active (x : R.X) : R.live (R.port x) := (R.page.pins.inside x).1
theorem cut (x : R.X) : R.keep (R.port x).1 = false := (R.page.pins.inside x).2

theorem endpoint {x : Dart E} (m : R.keep x.1 = true) : R.live x :=
  induced_ends p R.area x m

theorem edgeEnds (e : E) : R.keep e = true ↔
    R.area (p e).1 = true ∧ R.area (p e).2 = true := Bool.and_eq_true_iff

theorem contains {x} (h : R.term x) : R.openSet x := by
  obtain ⟨b,rfl⟩ := h
  exact R.active b

theorem arc_live (x : R.X) (t : Dart E) (m : t ∈ R.page.arc x) : R.live t :=
  (R.page.region.stays (j := R.tag x) ⟨R.active _,rfl⟩
    ((R.page.compress.leg x).walk.around m).1).1

theorem gap_inside (x : R.X) : gap R.keep R.page.arc x ⊆ R.edges := by
  intro e m
  exact List.mem_filter.mpr ⟨R.page.region.labels _,(member_read m).1⟩

theorem copies : ∀ w, w ∈ R.rest → w ⊆ R.edges := by
  intro w t
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp t
  exact fun _ m => List.mem_filter.mpr ⟨R.page.region.labels _,(member_read m).1⟩

end Panel

def oldSet (C : Bool → Panel p d r L) : Signal E :=
  fun e => (C false).keep e || (C true).keep e

abbrev DoublePins (C : Bool → Panel p d r L) := Sigma fun i => (C i).X

def mergedPins (C : Bool → Panel p d r L) (x : DoublePins C) := (C x.1).port x.2
def hopBoth (C : Bool → Panel p d r L) (x : DoublePins C) : DoublePins C :=
  ⟨x.1,(C x.1).page.hop x.2⟩
def arcBoth (C : Bool → Panel p d r L) (x : DoublePins C) := (C x.1).page.arc x.2
def betweenEdges (R : Panel p d r L) (C : Bool → Panel p d r L) (e : E) :=
  R.keep e = true ∧ oldSet C e = false

structure Union (R : Panel p d r L) (C : Bool → Panel p d r L) : Prop where
  all : ∀ x, R.openSet x ↔ ∃ i, (C i).openSet x
  disjoint : ∀ i j x, (C i).openSet x → (C j).openSet x → i = j
  connected : ∃ e, betweenEdges R C e

theorem old_hit (C : Bool → Panel p d r L) (e : E) :
    oldSet C e = true ↔ ∃ i, (C i).keep e = true := by
  rw [oldSet,Bool.or_eq_true]
  exact ⟨fun h => h.elim (fun z => ⟨false,z⟩) (fun z => ⟨true,z⟩),
    fun ⟨i,z⟩ => by cases i; exact .inl z; exact .inr z⟩

namespace Union
variable (z : Union R C)
include z

theorem enlarge {i : Bool} {x : Dart E} (h : (C i).live x) : R.live x :=
  (z.all _).mpr ⟨i,h⟩

theorem includeEdge (e : E) (m : oldSet C e = true) : R.keep e = true := by
  obtain ⟨i,h⟩ := (old_hit C e).mp m
  obtain ⟨a,b⟩ := ((C i).edgeEnds e).mp h
  exact (R.edgeEnds e).mpr ⟨(z.all _).mpr ⟨i,a⟩,(z.all _).mpr ⟨i,b⟩⟩

theorem localBit {i : Bool} {x : Dart E} (h : (C i).live x) :
    oldSet C x.1 = (C i).keep x.1 := by
  apply Bool.eq_iff_iff.mpr
  rw [old_hit]
  constructor
  · rintro ⟨j,t⟩
    obtain rfl := z.disjoint _ _ _ h ((C j).endpoint t)
    exact t
  · exact fun e => ⟨i,e⟩

omit z in
theorem pin_owner (x : DoublePins C) : (C x.1).live (mergedPins C x) :=
  (C x.1).active _

theorem joint : Gates p R.area (oldSet C) (mergedPins C) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    change (C i).port x = (C j).port y at e
    have h : (C j).live ((C i).port x) := e.symm ▸ (C j).active y
    obtain rfl := z.disjoint _ _ _ ((C i).active x) h
    obtain rfl := (C i).page.pins.inj e
    rfl
  · intro t
    constructor
    · rintro ⟨x,rfl⟩
      have h := pin_owner x
      exact ⟨z.enlarge h,(z.localBit h).trans ((C x.1).cut x.2)⟩
    · rintro ⟨l,t₁⟩
      obtain ⟨i,q⟩ := (z.all _).mp l
      have inside : (C i).live t := q
      obtain ⟨x,h⟩ := ((C i).page.pins.labels _).mpr
        ⟨inside,(z.localBit inside).symm.trans t₁⟩
      exact ⟨⟨i,x⟩,h⟩

theorem oldGap (x : DoublePins C) :
    gap (oldSet C) (arcBoth C) x = gap (C x.1).keep (C x.1).page.arc x.2 :=
  read_eq fun t m => z.localBit ((C x.1).arc_live x.2 t m)

theorem oldArc : Compression (spin r (oldSet C)) (mergedPins C) (hopBoth C) (arcBoth C) := by
  refine ⟨z.joint.inj,?_⟩
  rintro ⟨i,x⟩
  obtain ⟨l,e,h⟩ := (C i).page.compress.leg x
  have active (t) (m : t ∈ l) := (C i).arc_live x t (by rw [e]; exact .tail _ m)
  refine ⟨l,e,?_⟩
  change First _ _ (spin r (oldSet C) ((C i).port x)) ((C i).port ((C i).page.hop x)) _
  have eq (t : Dart E) (b : (C i).live t) :
      spin r (oldSet C) t = spin r (C i).keep t := by simp [spin,move,z.localBit b]
  rw [eq _ ((C i).active x)]
  refine ⟨h.walk.replace (fun t m => (eq t (active t m)).symm),
    ⟨⟨i,_⟩,rfl⟩,?_⟩
  intro t m y
  have q := (z.joint.labels t).mp y
  exact h.openRun t m (((C i).page.pins.labels _).mpr
    ⟨active t m,(z.localBit (active t m)).symm.trans q.2⟩)

end Union
end Reach.Tape
