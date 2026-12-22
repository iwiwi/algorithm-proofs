module
public import Reach.MirrorSeam

@[expose] public section

/-! Empty and unmarked facial words remain even. Unmarked
orbits can be transferred by any permutation of their departures. -/
namespace Reach.Tape
open Flux
variable {X F : Type} {tag : X → F} {f : Bool → F} {two : Bool} {extra : List F}

theorem Names.untouched (n : Names tag f two extra) (k : two = true)
    (j : F) (m : j ∈ extra) : ¬imageOf tag j := by
  rintro ⟨x,rfl⟩
  have absent (i : Bool) : f i ∉ extra :=
    (List.nodup_cons.mp (List.nodup_cons.mp (n.all k i).unique).2).1
  rcases n.cover x with h|h <;> exact absent _ (h ▸ m)

end Reach.Tape
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F J K : Type} [DecidableEq F] [DecidableEq K]
    {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {q : Ends Nat J} {c : Ends K J} {s : Dart J → Dart J} {A : List J}
    {R : Panel p d r L} {S : Panel q c s A} {b : Bool} {u : E → J}
namespace Mirror
variable (m : Mirror R S u b)
include m

variable [DecidableEq E] [DecidableEq J] {z : Page R S u b} (h : Recut R S u b z)
include h

theorem kept_orbit {x : Dart E} (a : R.live x) {j : K} (link : S.faceAt (mapSlot R u b x) = j) :
    ((R.page.rings (R.faceAt x)).map (mapSlot R u b)).Perm (z.rings j) := by
  have r := R.page.visits.visits (R.faceAt x)
  have t := z.visits.visits j
  rw [h.index] at t
  refine tally (map_nd r.1 (fun _ l _ k eq =>
    m.distinct ((r.2 _).mp l).1 ((r.2 _).mp k).1 eq)) t.1 ?_
  intro y
  rw [List.mem_map,t.2]
  constructor
  · rintro ⟨v,s,rfl⟩
    obtain ⟨l,eq⟩ := (r.2 _).mp s
    exact ⟨m.image l,((m.same_face l a).mpr eq).trans link⟩
  rintro ⟨l,eq⟩
  obtain ⟨v,k,rfl⟩ := m.cover (show S.live y from l)
  exact ⟨v,(r.2 _).mpr ⟨k,(m.same_face k a).mp (eq.trans link.symm)⟩,rfl⟩

theorem word_perm {x : Dart E} (a : R.live x) {j : K} (link : S.faceAt (mapSlot R u b x) = j) :
    ((R.words (R.faceAt x)).map u).Perm (z.words j) := by
  have t := m.kept_orbit h a link
  have v := R.page.visits.visits (R.faceAt x)
  have eq := m.mapped_read (w := R.page.rings (R.faceAt x))
    (fun _ k => ((v.2 _).mp k).1)
  change ((read R.keep _).map u).Perm _
  rw [← eq]
  exact (t.filter _).map _

theorem hidden {x : Dart E} (a : R.live x) {j : K} (link : S.faceAt (mapSlot R u b x) = j)
    (two : z.two = true) (member : j ∈ z.extra) :
    R.faceAt x ∈ R.page.extra := by
  apply R.page.choice.hidden
  rintro ⟨y,t⟩
  have eq := (m.same_face (R.active y) a).mpr t
  apply z.choice.untouched two j member
  rw [h.index]
  exact ⟨y,eq.trans link⟩

theorem flat_words {t : Signal E} {v : Signal J} (two : z.two = true)
    (kept : ∀ e, R.keep e = true → v (u e) = t e)
    (f : flat R.rest t) : flat (z.extra.map z.words) v := by
  rintro _ m'
  obtain ⟨j,member,rfl⟩ := List.mem_map.mp m'
  by_cases nil : z.rings j = []
  · rw [Survey.words,nil]; rfl
  obtain ⟨y,e⟩ := List.exists_mem_of_ne_nil _ nil
  have a := (z.visits.visits j).2 y |>.mp e
  rw [h.index] at a
  obtain ⟨x,l,rfl⟩ := m.cover (show S.live y from a.1)
  have k := m.hidden h l a.2 two member
  have b := m.word_perm h l a.2
  have word : R.words (R.faceAt x) ∈ R.rest := List.mem_map.mpr ⟨_,k,rfl⟩
  have same : ∀ e, e ∈ R.words (R.faceAt x) → v (u e) = t e :=
    fun _ hit => kept _ (List.mem_filter.mp (R.copies _ word hit)).2
  exact (perm b v).symm.trans ((mapped same).trans (f _ word))

end Mirror
end Reach.Tape
