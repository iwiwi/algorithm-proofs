module
public import Reach.Binders

@[expose] public section

/-! Disjoint ownership of all strip and child labels, and reuse of
the chosen last gap of each exposed child circle. -/
namespace Reach.Tape
open Flux Words Ribbons
variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}
    {t : Ledger R C} {m : DoublePins C → DoublePins C}
    {w : Route t} {s : Splice w E}

def origin (R : Panel p d r L) (C : Bool → Panel p d r L) (e : E) :
    Sum Bool (Strip R C) :=
  if h : R.keep e = true ∧ oldSet C e = false then .inr ⟨e,h⟩ else .inl ((C true).keep e)

theorem origin_child (z : Union R C) (i : Bool) (e : E) (m : e ∈ (C i).edges) :
    origin R C e = .inl i ∧ e ∈ R.edges := by
  have hit : (C i).keep e = true := (List.mem_filter.mp m).2
  have x := (old_hit _ _).mpr ⟨i,hit⟩
  refine ⟨?_,List.mem_filter.mpr ⟨R.page.region.labels _,z.includeEdge _ x⟩⟩
  rw [origin,dite_eq_right (fun b => Bool.false_ne_true (b.2.symm.trans x))]
  apply congrArg Sum.inl
  cases i with
  | true => exact hit
  | false =>
    cases b : (C true).keep e
    · rfl
    have bad := z.disjoint false true _ (((C false).edgeEnds e).mp hit).1
      (((C true).edgeEnds e).mp b).1
    contradiction

theorem divide (z : Union R C) (h : Filed t m) (o : Ready s) :
    ∃ a : Partition s R.edges, (∀ i, a.part i = (C i).edges) ∧ (∀ i, a.hidden i = (C i).rest) := by
  refine ⟨⟨origin R C,fun i => (C i).edges,fun i => (C i).rest,?_,?_,origin_child z,?_,
      o.hide,fun i => (C i).copies⟩,fun _ => rfl,fun _ => rfl⟩
  · intro b
    rw [o.strips,origin,dite_eq_left (show R.keep b.val = true ∧ oldSet C b.val = false from b.property)]
  · intro b
    rw [o.strips]
    exact List.mem_filter.mpr ⟨R.page.region.labels _,b.property.1⟩
  · intro x
    rw [h.owner,h.hole,o.old,z.oldGap]
    exact (C x.1).gap_inside _

theorem Panel.named (Y : Panel p d r L) (j : {u : F // imageOf Y.tag u}) :
    j.val = Y.page.f false ∨ j.val = Y.page.f true := by
  obtain ⟨x,h⟩ := j.property
  rw [← h]
  exact Y.page.choice.cover x

theorem Panel.pair (Y : Panel p d r L) (v q : {u : F // imageOf Y.tag u}) (ne : v ≠ q) :
    Y.page.two = true ∧ ∀ t : {u : F // imageOf Y.tag u}, t = v ∨ t = q := by
  have diff : v.val ≠ q.val := fun e => ne (Subtype.ext e)
  have b := Y.named v
  have c := Y.named q
  constructor
  · cases h : Y.page.two
    · have eq := Y.page.choice.one h
      rw [eq] at b c
      exact False.elim (diff ((b.elim id id).trans (c.elim id id).symm))
    · rfl
  · intro a
    have t := Y.named a
    have e : a.val = v.val ∨ a.val = q.val := by grind
    exact e.imp Subtype.ext Subtype.ext

theorem distinct_windows (h : Filed t m) (i : Bool) (y v : Window C)
    (l : t.owner y = i) (r : t.owner v = i) (ne : y ≠ v) :
    (C i).page.two = true ∧ ∀ q, t.owner q = i → q = y ∨ q = v := by
  rw [h.owner] at *
  obtain ⟨b,y⟩ := y
  obtain ⟨c,v⟩ := v
  change b = i at l
  change c = i at r
  subst b; subst c
  obtain ⟨on,w⟩ := (C i).pair y v (fun e => ne (congrArg (Sigma.mk i) e))
  refine ⟨on,?_⟩
  rintro ⟨a,q⟩ e
  change a = i at e
  subst a
  exact (w q).imp (congrArg (Sigma.mk i)) (congrArg (Sigma.mk i))

theorem transfer (z : Union R C) (h : Filed t m) (o : Ready s)
    (i : Bool) (on : (C i).page.two = true) (v : Window C) (own : t.owner v = i) :
    ∃ j l, aligned ((l++[t.last v]).map s.gap) ((C i).page.intervals j) ∧
      ∀ x, t.hole x = v → x ∈ l++[t.last v] := by
  obtain ⟨b,q⟩ := v
  rw [h.owner] at own
  change b = i at own
  subst b
  obtain ⟨l,x,e,last⟩ := h.last i q
  have pick : ∃ j, q.val = (C i).page.f j :=
    ((C i).named q).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨j,n⟩ := pick
  refine ⟨j,l.map (Sigma.mk i),?_,?_⟩
  · left
    rw [last,← List.map_singleton (f := Sigma.mk i),← List.map_append,← e,List.map_map]
    have row : (C i).page.band j = (C i).page.seq q.val := by simp [Survey.band,rows,on,n]
    rw [Survey.intervals,row]
    apply List.map_congr_left
    intro y _
    rw [o.old]
    exact z.oldGap ⟨i,y⟩
  · rintro ⟨b,y⟩ eq
    rw [h.hole] at eq
    have side : b = i := congrArg Sigma.fst eq
    subst b
    have label : (C i).tag y = q.val := by
      simpa [window,Sigma.mk.injEq,Subtype.ext_iff] using eq
    have hit := (((C i).page.order q.val).full y).mpr label
    rw [last,← List.map_singleton (f := Sigma.mk i),← List.map_append,← e]
    exact List.mem_map_of_mem hit

end Reach.Tape
