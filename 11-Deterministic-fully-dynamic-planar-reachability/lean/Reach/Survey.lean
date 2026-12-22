module
public import Reach.Allocation
public import Reach.Hierarchy

@[expose] public section

/-! Derivation of a disk or a two-face chart from the dart permutation,
a connected region, distinct attachment labels, and a two-face bound. -/
namespace Reach.Tape
open Flux Words Contours Ribbons
variable {E F X : Type} [DecidableEq F] {p : Ends Nat E} {d : Ends F E}
  {r : Dart E → Dart E} {i : F → F} {a : Signal Nat} {k : Signal E}
  {L : List E} {W : List F} {u : X → Dart E}

structure Survey (p : Ends Nat E) (d : Ends F E) (r : Dart E → Dart E)
    (L : List E) (a : Signal Nat) (k : Signal E) (u : X → Dart E) where
  index : F → F
  region : Region p d r index a k L
  pins : Gates p a k u
  unique : Inject (anchor p u)
  hop : X → X
  arc : X → List (Dart E)
  compress : Compression (spin r k) u hop arc
  rings : F → List (Dart E)
  visits : Book p (relabel d index) r a k rings
  seq : F → List X
  order : ∀ j, Loop hop (anchor (relabel d index) u) j (seq j)
  expand : ∀ j, seq j ≠ [] → rings j = (seq j).flatMap arc
  f : Bool → F
  two : Bool
  extra : List F
  choice : Names (anchor (relabel d index) u) f two extra

variable [DecidableEq E]

theorem survey (o : Region p d r i a k L) (pins : Gates p a k u) (faces : Universe W)
    (uniq : Inject (anchor p u)) (small : Budget (imageOf (anchor (relabel d i) u)) 2) :
    ∃ s : Survey p d r L a k u, s.index = i := by
  obtain ⟨h,b,c⟩ := compress _ (spin_inj o.rot k) _ (all_slots o.labels) u pins.inj
  obtain ⟨rings,seq,t,l,m⟩ := face_deck o pins c
  obtain ⟨f,two,e,y⟩ := names faces small
  exact ⟨⟨i,o,pins,uniq,h,b,c,rings,t,seq,l,m,f,two,e,y⟩,rfl⟩

namespace Survey
variable (s : Survey p d r L a k u)
def tag := anchor (relabel d s.index) u
def words (j : F) := read k (s.rings j)
def band := rows s.f s.two s.seq
def view := seats (anchor p u) s.band
def intervals (j : Bool) := (s.band j).map (gap k s.arc)
def record (D : Rel Nat) (base : Nat) : Record E :=
  ⟨L.filter k,D,imageOf (anchor p u),base,total s.view,s.two,s.extra.map s.words,s.intervals⟩

omit [DecidableEq E] in
theorem seating : Seating (anchor p u) s.band := assigned s.choice s.order s.unique

omit [DecidableEq E] in
theorem term : Fitted s.view (imageOf (anchor p u)) := s.seating.matches

omit [DecidableEq E] in
theorem count [DecidableEq X] {v : List X} (all : ∀ x, x ∈ v) (free : v.Nodup) :
    total s.view = v.length := count_all s.seating all free

omit [DecidableEq E] in
theorem traces (j : Bool) (eq : s.band j = s.seq (s.f j))
    (hit : s.band j ≠ []) :
    ∃ x, Gaps p x x (s.intervals j) (stops (s.view.port j) (s.view.len j)) ∧
      (s.intervals j).flatten = s.words (s.f j) := by
  have non : s.seq (s.f j) ≠ [] := eq ▸ hit
  obtain ⟨x,t⟩ := (s.order (s.f j)).circle.resolve_left non
  unfold intervals view seats words
  rw [list_stops,places,eq,s.expand _ non,read_join]
  exact ⟨_,travel_gaps s.region.rot s.compress t.line,rfl⟩

theorem chart (h : s.two = true) :
    ∃ b, Chart s.view (imageOf (anchor p u)) p (relabel d s.index)
      (L.filter k) s.f s.extra s.words b s.intervals := by
  have pos (j : Bool) : s.band j ≠ [] := assigned_both s.choice s.order h j
  have t (j : Bool) := s.traces j (by simp [band,rows,h]) (pos j)
  refine ⟨_,s.term,?_,s.region.tours s.visits,s.choice.all h,
    fun j => (Classical.choose_spec (t j)).1,
    fun j => (Classical.choose_spec (t j)).2⟩
  exact fun j => by
    rw [view,seat_count]
    exact List.length_pos_iff.mpr (pos j)

theorem disk (h : s.two = false) :
    Disk s.view (imageOf (anchor p u)) p (L.filter k) (s.extra.map s.words) := by
  have no : s.view.len true = 0 := by simp [view,seat_count,band,rows,h]
  refine ⟨s.term,as_words s.region.plane (s.choice.single h) (s.region.tours s.visits),
    s.region.plane.distinct,?_,?_⟩
  · intro j t
    cases j
    · exact no
    · omega
  intro j t
  cases j
  · have pos : s.band false ≠ [] := by
      rw [view,seat_count] at t
      exact List.length_pos_iff.mp t
    obtain ⟨x,g,e⟩ := s.traces false rfl pos
    refine ⟨s.words (s.f false),List.mem_map.mpr ⟨_,(s.choice.single h).all _,rfl⟩,?_⟩
    rw [← e]
    exact rim (as_trip g)
  · omega

theorem leaf {D : Rel Nat} {base : Nat} (h : s.two = false)
    (real : InGraph D p (L.filter k))
    (space : ∀ x, imageOf (anchor p u) x → x < base) :
    Built p (s.record D base) := by
  unfold record
  rw [h]
  exact .leaf (s.disk h) real space

end Survey
end Reach.Tape
