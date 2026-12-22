module
public import Reach.SignedBuild

@[expose] public section

/-! Recover each parent gap by first return on the two tables of old
pins. The arc lists in the specification serve only in the proof. -/
namespace Reach.Feed
open Tape Flux Words Ribbons Contours
variable {X Y : Type} {E F : Type} [DecidableEq F] {p : Ends Nat E}
  {d : Ends F E} {r : Dart E → Dart E} {L : List E}
  {R : Panel p d r L} {C : Bool → Panel p d r L}
  {m : DoublePins C → DoublePins C} {t : Ledger R C}
  {w : Route t}

def allPins (C : Bool → Panel p d r L) : List (DoublePins C) :=
  (C false).pins.map (Sigma.mk false) ++ (C true).pins.map (Sigma.mk true)

def size (C : Bool → Panel p d r L) := (C false).count + (C true).count

theorem size_eq (C : Bool → Panel p d r L) : (allPins C).length = size C := by
  simp [allPins,size,Panel.pin_count]

theorem present (x : DoublePins C) : x ∈ allPins C := by
  obtain ⟨i,y⟩ := x
  apply List.mem_append.mpr
  cases i
  · exact .inl (List.mem_map_of_mem ((C false).pin_all y))
  · exact .inr (List.mem_map_of_mem ((C true).pin_all y))

theorem label_bound (z : Union R C) (t : Ledger R C) : t.labels.length ≤ size C + (C false).count := by
  classical
  let key : Sum (Strip R C) (Window C) → Sum E (DoublePins C) :=
    Sum.elim (fun b => .inl b.val) (fun v => .inr (t.last v))
  have inj : Inject key := by
    rintro (x|x) (y|y) eq <;> simp [key] at eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    exact congrArg Sum.inr ((t.valid x).symm.trans ((congrArg t.hole eq).trans (t.valid y)))
  let slots : List (Sum E (DoublePins C)) :=
    (connectors R C).map Sum.inl ++ (allPins C).map Sum.inr
  have sub : t.labels.map key ⊆ slots := by
    intro a b
    obtain ⟨e|v,_,rfl⟩ := List.mem_map.mp b
    · exact List.mem_append.mpr (.inl (List.mem_map_of_mem ((connector_eq z _).mpr e.property)))
    exact List.mem_append.mpr (.inr (List.mem_map_of_mem (present _)))
  have k := Same.smaller (map_nd t.names.unique (fun _ _ _ _ => inj)) sub
  simp only [slots,List.length_append,List.length_map,size_eq] at k
  have := connector_count R C
  omega

def follow (next : X → X) (inside : Signal X) : Nat → X → List X
  | 0,_ => []
  | k+1,x => x :: (if inside (next x) then follow next inside k (next x) else [])

theorem followed {x y : X} {next : X → X} {inside : Signal X} {l : List X}
    (h : Line next x y l) (start : l ≠ []) (stop : inside y = false)
    (through : ∀ z, z ∈ l.tail → inside z = true) (n : Nat) (fuel : l.length ≤ n) :
    follow next inside n x = l := by
  induction h generalizing n with
  | stop => contradiction
  | @go x y l h ih =>
    cases n
    · simp at fuel
    case succ n =>
      rw [follow]
      by_cases empty : l = []
      · subst l
        rw [nil_line h,stop]; rfl
      have m : next x ∈ l := by cases h <;> simp_all
      rw [ite_eq_left (through _ m)]
      exact congrArg _ (ih empty stop (fun z e => through z (List.mem_of_mem_tail e))
        n (Nat.le_of_succ_le_succ fuel))

theorem concat (l : List Y) (c : Y → List X) (u : X → List E) :
    (l.map c).flatten.flatMap u = l.flatMap (fun y => (c y).flatMap u) := by
  induction l with
  | nil => rfl
  | cons y l ih => simp [ih]

theorem ring_once (R : Panel p d r L) (j) :
    ((R.page.band j).flatMap R.page.arc).Nodup := by
  unfold Survey.band Tape.rows
  split
  · simp
  by_cases miss : R.page.seq (R.page.f j) = []
  · simp [miss]
  rw [← R.page.expand _ miss]
  exact (R.page.visits.visits _).1

def interior (R : Panel p d r L) (C : Bool → Panel p d r L) (x : DoublePins C) :=
  R.keep (mergedPins C x).1

theorem route_one (g : Pairing R C m) (y : R.X) :
    ∃ x l, (mergedPins C ∘ m) x = R.port y ∧
      R.page.arc y = l.flatMap (pass (mergedPins C) m (arcBoth C)) ∧
      ∀ n, l.length ≤ n → follow (m ∘ hopBoth C) (interior R C) n x = l := by
  obtain ⟨x,e⟩ := g.survives R.page.pins y
  obtain ⟨z,q⟩ := g.survives R.page.pins (R.page.hop y)
  have first := (R.page.compress.leg y).walk
  rw [←e,←q] at first
  obtain ⟨l,line,exp⟩ := g.after.split first
  have off (a : DoublePins C) : interior R C a = false ↔ imageOf R.port ((mergedPins C ∘ m) a) := by
    rw [R.page.pins.labels,unglued]
    have on := (g.entries.inside (m a)).1
    simp only [Function.comp_apply,on,true_and,interior]
    rw [g.mate,move]; split <;> rfl
  refine ⟨x,l,e,exp,fun n fuel => followed line ?_ ((off _).mpr ⟨_,q.symm⟩) ?_ n fuel⟩
  · obtain ⟨v,a,_⟩ := R.page.compress.leg y
    intro k; rw [k,List.flatMap_nil,a] at exp; contradiction
  · intro v hit
    cases l with
    | nil => contradiction
    | cons a l =>
      obtain ⟨b,k,s⟩ := R.page.compress.leg y
      rw [List.flatMap_cons,pass,List.cons_append,k,List.cons.injEq] at exp
      have mem : (mergedPins C ∘ m) v ∈ b := by
        rw [exp.2]
        exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨v,hit,.head _⟩))
      have no := s.openRun _ mem
      cases bit : interior R C v
      · exact False.elim (no ((off v).mp bit))
      rfl

variable [DecidableEq E]

def index {D : Type} [DecidableEq D] (f : X → D) : List X → D → Option X
  | [] => fun _ => none
  | a::l =>
    let old := index f l
    fun x => if x = f a then some a else old x

theorem lookup {D : Type} [DecidableEq D] {f : X → D} {l : List X} {x : X}
    (inj : Inject f) (m : x ∈ l) : index f l (f x) = some x := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    simp only [index]
    split
    · rename_i e; rw [inj e]
    · rename_i ne
      exact ih ((List.mem_cons.mp m).resolve_left (fun e => ne (congrArg _ e)))

def segments (R : Panel p d r L) (C : Bool → Panel p d r L)
    (m : DoublePins C → DoublePins C) (j : Bool) :=
  (R.page.band j).map fun y =>
    match index (mergedPins C ∘ m) (allPins C) (R.port y) with
    | none => []
    | some x => follow (m ∘ hopBoth C) (interior R C) (size C) x

theorem within_sum {l : List (List X)} {a : List X} (e : a ∈ l) :
    a.length ≤ l.flatten.length := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rw [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp e with rfl|m
    · omega
    have := ih m; omega

theorem segments_ok (g : Pairing R C m) (j : Bool) :
    (segments R C m j).flatten.length ≤ size C ∧
    (segments R C m j).length = R.page.view.len j ∧
    R.page.intervals j = (segments R C m j).map
      (List.flatMap (gap R.keep (pass (mergedPins C) m (arcBoth C)))) := by
  classical
  let start := fun y => Classical.choose (route_one g y)
  have sec (y) := Classical.choose_spec (route_one g y)
  let part := fun y => Classical.choose (sec y)
  have spec (y) := Classical.choose_spec (sec y)
  let l := R.page.band j
  let chunks := l.map part
  have exp : l.flatMap R.page.arc =
      chunks.flatten.flatMap (pass (mergedPins C) m (arcBoth C)) := by
    rw [concat]
    exact congrArg (fun f => l.flatMap f) (funext (fun y => (spec y).2.1))
  have proj := g.after.project (pred := fun z => decide (imageOf (mergedPins C ∘ m) z))
    (by simp) exp
  have nd : chunks.flatten.Nodup :=
    unmap (j := mergedPins C ∘ m) (proj ▸ (ring_once R j).sublist List.filter_sublist)
  have bound := Same.smaller nd (show chunks.flatten ⊆ allPins C from fun {_} _ => present _)
  rw [size_eq] at bound
  have eq : segments R C m j = chunks := by
    apply List.map_congr_left
    intro y mem
    have lim := Nat.le_trans (within_sum (List.mem_map_of_mem (f := part) mem)) bound
    have target : mergedPins C (m (start y)) = R.port y := (spec y).1
    rw [← target,show mergedPins C (m (start y)) = (mergedPins C ∘ m) (start y) from rfl,
        lookup g.after.inject (present _)]
    exact (spec y).2.2 _ lim
  rw [eq]
  refine ⟨bound,by rw [Survey.view,seat_count]; exact List.length_map _, ?_⟩
  rw [Survey.intervals,List.map_map]
  refine List.map_congr_left (fun y _ => ?_)
  change gap _ _ _ = (part y).flatMap _
  rw [gap,(spec y).2.1,lighter]; rfl

end Reach.Feed
