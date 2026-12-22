module
public import Reach.OrbitWords
public import Reach.ReturnMap

@[expose] public section

/-! Read a restricted face, skipping the walks between exposed
incidences. Only retained vertices with an erased dart give marks. -/
namespace Reach.Tape
open Flux Words
variable {E V F J X : Type} {r : Dart E → Dart E} {k : Signal E}
    {p : Ends V E} {d : Ends F E} {i : F → J} {L : List E}
    {x y : Dart E} {w : List (Dart E)} {a : Signal V} {j : J}
    {u : X → Dart E} {g : X → X} {arc : X → List (Dart E)}
    {l : List X} {A B : X}

def unglued (p : Ends V E) (a : Signal V) (k : Signal E) (x : Dart E) :=
  a (site p x) = true ∧ k x.1 = false

structure Gates (p : Ends V E) (a : Signal V) (k : Signal E) (u : X → Dart E) : Prop where
  inj : Inject u
  labels : ∀ x, imageOf u x ↔ unglued p a k x

def gap (k : Signal E) (arc : X → List (Dart E)) (x : X) := read k (arc x)
def anchor (p : Ends V E) (u : X → Dart E) (x : X) := site p (u x)

theorem Gates.inside (z : Gates p a k u) (v : X) : unglued p a k (u v) :=
  (z.labels _).mp ⟨_,rfl⟩

theorem unmap {A B : Type} {j : A → B} {l : List A} (h : (l.map j).Nodup) :
    l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨m,k⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun t => m (List.mem_map_of_mem t),ih k⟩

theorem pull {A B : Type} {j : A → B} {l : List A} (h : Inject j) (x : A) :
    j x ∈ l.map j ↔ x ∈ l := by
  constructor
  · intro m
    obtain ⟨b,e,t⟩ := List.mem_map.mp m
    exact h t ▸ e
  · exact List.mem_map_of_mem

theorem read_join (k : Signal E) (arc : X → List (Dart E)) (v : List X) :
    read k (v.flatMap arc) = (v.map (gap k arc)).flatten := by
  induction v with
  | nil => rfl
  | cons x v ih => simp [gap,read] at ih ⊢; exact ih

theorem travel_gaps (o : Orders p d r) (c : Compression (spin r k) u g arc)
    (path : Line g A B l) :
    Gaps p (anchor p u A) (anchor p u B) (l.map (gap k arc)) (l.map (anchor p u)) := by
  induction path with
  | stop => exact .nil _
  | go _ ih => exact .step (walking o (c.leg _).walk) ih

theorem as_trip {b z : V} {K : List (List E)} {v : List V} (h : Gaps p b z K v) :
    Trip p b z K.flatten v := by
  induction h with
  | nil => exact .endAt (.nil _)
  | step w _ ih => exact Trip.visit (a := []) (.nil _) (ih.before w)

structure Loop (g : X → X) (f : X → J) (j : J) (seq : List X) : Prop where
  full : ∀ v, v ∈ seq ↔ f v = j
  circle : seq = [] ∨ ∃ b, Ring g b seq

theorem Loop.once {f : X → J} (t : Loop g f j l) : l.Nodup := by
  rcases t.circle with e|⟨_,q⟩
  · simp [e]
  · exact q.once

theorem Loop.between {f : X → J} (t : Loop g f j l) (m : f A = j) (n : f B = j) :
    Path (Step g) A B := by
  have y := (t.full A).mpr m
  have z := (t.full B).mpr n
  rcases t.circle with e|⟨_,q⟩
  · simp [e] at y
  · exact (q.backward y).trans (q.mem.mp z)

theorem project_ring {Y : Type} {m : X → Y} {s : Y → Y} {g : X → X}
    {l : List X} {w : List Y} {pred : Signal Y}
    {arc : X → List Y} (c : Compression s m g arc)
    {b : X} (q : Ring s (m b) w) (line : Line g b b l)
    (expand : w = l.flatMap arc)
    (rule : ∀ z, z ∈ w → (pred z = true ↔ imageOf m z)) :
    Ring g b l ∧ ∀ x, x ∈ l ↔ m x ∈ w := by
  have order := c.project rule expand
  have iff (x : X) : x ∈ l ↔ m x ∈ w := by
    rw [← pull c.inject,← order,List.mem_filter]
    exact ⟨And.left,fun h => ⟨h,(rule _ h).mpr ⟨_,rfl⟩⟩⟩
  exact ⟨⟨line,(iff b).mpr q.start,unmap (j := m) (order ▸ q.once.sublist List.filter_sublist)⟩,iff⟩

variable [DecidableEq V] [DecidableEq J] [DecidableEq E]

theorem face_loop (o : Region p d r i a k L)
    (z : Gates p a k u) (c : Compression (spin r k) u g arc)
    (start : anchor (relabel d i) u A = j) (q : Ring (spin r k) (u A) w) :
    ∃ v, Loop g (anchor (relabel d i) u) j v ∧
      Ring g A v ∧ w = v.flatMap arc := by
  obtain ⟨v,h,e⟩ := c.split q.line
  have full := o.visits ⟨(z.inside A).1,start⟩ q
  have rule : ∀ t, t ∈ w → ((!(k t.1)) = true ↔ imageOf u t) := by
    intro t m
    simp [z.labels,unglued,((full.2 _).mp m).1]
  obtain ⟨closed,hits⟩ := project_ring (pred := fun t => !(k t.1)) c q h e rule
  refine ⟨v,⟨?_,.inr ⟨_,closed⟩⟩,closed,e⟩
  intro t
  rw [hits,full.2,inFace]
  exact ⟨And.right,fun e => ⟨(z.inside t).1,e⟩⟩

theorem face_deck (o : Region p d r i a k L)
    (z : Gates p a k u) (c : Compression (spin r k) u g arc) :
    ∃ (rings : J → List (Dart E)) (seq : J → List X),
      Book p (relabel d i) r a k rings ∧
      (∀ j, Loop g (anchor (relabel d i) u) j (seq j)) ∧
      ∀ j, seq j ≠ [] → rings j = (seq j).flatMap arc := by
  classical
  obtain ⟨base,t⟩ := o.book
  have pick (j : J) :
      ∃ w v, Visits p (relabel d i) a j w ∧
        (w = [] ∨ ∃ x, Ring (spin r k) x w) ∧
        Loop g (anchor (relabel d i) u) j v ∧ (v ≠ [] → w = v.flatMap arc) := by
    by_cases occ : ∃ b, anchor (relabel d i) u b = j
    · obtain ⟨b,m⟩ := occ
      obtain ⟨w,q⟩ := exists_ring _ (spin_inj o.rot k) _ (all_slots o.labels) (u b)
      obtain ⟨v,l,_,e⟩ := face_loop o z c m q
      exact ⟨w,v,o.visits ⟨(z.inside b).1,m⟩ q,.inr ⟨_,q⟩,l,fun _ => e⟩
    exact ⟨base j,[],t.visits j,t.order j,
      ⟨fun x => ⟨fun h => False.elim (by simp at h),fun h => False.elim (occ ⟨x,h⟩)⟩,.inl rfl⟩,
      fun e => False.elim (e rfl)⟩
  have second (j : J) := Classical.choose_spec (pick j)
  have got (j : J) := Classical.choose_spec (second j)
  exact ⟨_,_,⟨fun j => (got j).1,fun j => (got j).2.1⟩,
    fun j => (got j).2.2.1,fun j => (got j).2.2.2⟩

end Reach.Tape
