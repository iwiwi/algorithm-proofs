module
public import Reach.Surgery

@[expose] public section

/-! Counting the contributions of the old marks around an exposed
parent face, and obtaining the chunks in each surviving gap. -/
namespace Reach.Tape
open Flux Words Ribbons

variable {E V F X Y : Type} {r : Dart E → Dart E} {p : Ends V E} {a : Signal V}
    {old new : Signal E} {u : X → Dart E} {hop m : X → X}
    {arc : X → List (Dart E)} {v : Y → Dart E}
    {d : Ends F E} {L : List E} {i : F → F}

theorem tally {l k : List X} (z : l.Nodup) (h : k.Nodup) (t : ∀ x, x ∈ l ↔ x ∈ k) :
    l.Perm k := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  simp [z.count,h.count,t]

theorem visits_perm {l k : List (Dart E)} {j : F}
    (h : Visits p d a j l) (e : Visits p d a j k) : l.Perm k :=
  tally h.1 e.1 (fun _ => (h.2 _).trans (e.2 _).symm)

theorem lighter {l : List X} (k : Signal E) (arc : X → List (Dart E)) :
    read k (l.flatMap arc) = l.flatMap (gap k arc) := by
  rw [read_join,List.flatMap_def]

variable [DecidableEq V] [DecidableEq F] [DecidableEq E]

theorem reads {j : F} {w : List (Dart E)} {cells : List X}
    (o : Region p d r i a new L) (c : Compression (spin r new) u hop arc)
    (inside : ∀ x, a (site p (u x)) = true)
    (vis : Visits p (relabel d i) a j w) (nd : cells.Nodup)
    (names : ∀ t, t ∈ cells ↔ anchor (relabel d i) u t = j)
    (hit : imageOf (anchor (relabel d i) u) j) :
    (read new w).Perm (cells.flatMap (gap new arc)) := by
  classical
  obtain ⟨x,e⟩ := hit
  obtain ⟨t,q⟩ := exists_ring _ (spin_inj o.rot new) _ (all_slots o.labels) (u x)
  have raw : Visits p (relabel d i) a j t := o.visits ⟨inside x,e⟩ q
  obtain ⟨l,line,tape⟩ := c.split q.line
  obtain ⟨g,h⟩ := project_ring (pred := fun z => decide (imageOf u z)) c q line tape
    (by simp)
  have eq : l.Perm cells := by
    refine tally g.once nd (fun z => ?_)
    rw [h,raw.2,names,inFace]
    exact ⟨And.right,fun a => ⟨inside _,a⟩⟩
  apply (read_perm (visits_perm vis raw) new).trans
  rw [tape,lighter]
  exact eq.flatMap_right _

namespace Surgery

variable (h : Surgery p r a old new u hop arc m)
include h

omit [DecidableEq V] [DecidableEq E] in
theorem survives (o : Gates p a new v) (b : Y) : imageOf (u ∘ m) (v b) := by
  obtain ⟨l,e⟩ := o.inside b
  apply (h.image _).mpr
  apply (h.entries.labels _).mpr
  refine ⟨l,?_⟩
  cases eq : old (v b).1
  · rfl
  · rw [h.keep _ eq] at e
    contradiction

omit [DecidableEq V] [DecidableEq E] in
theorem get_chunk {f : Y → Y} {b : Y → List (Dart E)}
    (o : Gates p a new v) (t : Compression (spin r new) v f b) (y : Y) :
    ∃ l : List X, gap new b y = l.flatMap (gap new (pass u m arc)) := by
  obtain ⟨x,e⟩ := h.survives o y
  obtain ⟨z,q⟩ := h.survives o (f y)
  have first := (t.leg y).walk
  rw [← e,← q] at first
  obtain ⟨l,_,w⟩ := h.after.split first
  exact ⟨l,by rw [gap,w,lighter]⟩

omit [DecidableEq V] [DecidableEq E] in
theorem all_chunks {f : Y → Y} {b : Y → List (Dart E)}
    (o : Gates p a new v) (t : Compression (spin r new) v f b) (band : Bool → List Y) :
    ∃ chunks : Bool → List (List X), ∀ j, (band j).map (gap new b) =
      (chunks j).map (List.flatMap (gap new (pass u m arc))) := by
  have pick := h.get_chunk o t
  let w := fun y => Classical.choose (pick y)
  refine ⟨fun j => (band j).map w,fun j => ?_⟩
  rw [List.map_map]
  exact List.map_congr_left (fun y _ => Classical.choose_spec (pick y))

omit [DecidableEq V] [DecidableEq E] [DecidableEq F] in
theorem exposed (o : Gates p a new v)
    (j : F) (hit : imageOf (anchor d v) j) :
    imageOf (anchor d (u ∘ m)) j := by
  obtain ⟨y,rfl⟩ := hit
  obtain ⟨x,e⟩ := h.survives o y
  exact ⟨x,congrArg (site d) e⟩

theorem tally_face {j : F} {w : List (Dart E)} {cells : List X}
    (o : Region p d r i a new L)
    (vis : Visits p (relabel d i) a j w) (nd : cells.Nodup)
    (names : ∀ t, t ∈ cells ↔ anchor (relabel d i) (u ∘ m) t = j)
    (hit : imageOf (anchor (relabel d i) (u ∘ m)) j) :
    (read new w).Perm (cells.flatMap (gap new (pass u m arc))) :=
  reads o h.after (fun _ => (h.entries.inside _).1) vis nd names hit

end Surgery
end Reach.Tape
