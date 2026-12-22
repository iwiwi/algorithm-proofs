module
public import Reach.Filing

@[expose] public section

/-! The two sides of each new band have distinct pins, one in
each child. All old pins are in one of the identified windows. -/
namespace Reach.Tape
open Flux Words Ribbons

variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}

abbrev Pairing (R : Panel p d r L) (C : Bool → Panel p d r L) (m : DoublePins C → DoublePins C) :=
  Surgery p r R.area (oldSet C) R.keep (mergedPins C) (hopBoth C) (arcBoth C) m

abbrev Bands (R : Panel p d r L) (C : Bool → Panel p d r L) :=
  Ends (DoublePins C) (Strip R C)

structure Banks (b : Bands R C) : Prop where
  left : ∀ e, mergedPins C (b e).1 = (e.val,false)
  right : ∀ e, mergedPins C (b e).2 = (e.val,true)

theorem Union.banks (z : Union R C) : ∃ b : Bands R C, Banks b := by
  have pick (e : Strip R C) (s : Bool) : imageOf (mergedPins C) (e.val,s) :=
    (z.joint.labels _).mpr ⟨R.endpoint (x := (e.val,s)) e.property.1,e.property.2⟩
  exact ⟨fun e => (Classical.choose (pick e false),Classical.choose (pick e true)),
    fun e => Classical.choose_spec (pick e false),fun e => Classical.choose_spec (pick e true)⟩

variable {b : Bands R C} {m : DoublePins C → DoublePins C}

theorem Banks.diff (h : Banks b) (e : Strip R C) : (b e).1 ≠ (b e).2 := by
  intro eq
  have t := h.left e
  rw [eq,h.right] at t
  simp at t

theorem Banks.separate (h : Banks b) (e : Strip R C) : (b e).1.1 ≠ (b e).2.1 := by
  have l := Union.pin_owner (b e).1
  have t := Union.pin_owner (b e).2
  rw [h.left] at l
  rw [h.right] at t
  intro eq
  rw [← eq] at t
  have v := (old_hit C e.val).mpr
    ⟨(b e).1.1,((C (b e).1.1).edgeEnds e.val).mpr ⟨l,t⟩⟩
  have bad := v.symm.trans e.property.2
  contradiction

theorem Banks.link (h : Banks b) (g : Pairing R C m) (e : Strip R C) :
    m (b e).1 = (b e).2 ∧ m (b e).2 = (b e).1 := by
  constructor <;> apply g.entries.inj <;>
    simp [g.mate,h.left,h.right,move,twin,e.property.1]

theorem binary_unique {x y z : Bool} (h : x ≠ y) (j : x ≠ z) : y = z := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem Banks.connected (h : Banks b) (z : Union R C) (g : Pairing R C m)
    (i j : Bool) :
    Path (fun k l => ∃ x, (window C x).1 = k ∧ (window C (m x)).1 = l) i j := by
  by_cases same : i = j
  · exact same ▸ Path.nil
  obtain ⟨a,q⟩ := z.connected
  let e : Strip R C := ⟨a,q⟩
  have ne := h.separate e
  apply Path.edge
  by_cases t : (b e).1.1 = i
  · refine ⟨(b e).1,t,?_⟩
    rw [(h.link g e).1]
    change (b e).2.1 = j
    exact binary_unique (t ▸ ne) same
  refine ⟨(b e).2,?_,?_⟩
  · change (b e).2.1 = i
    exact binary_unique ne t
  rw [(h.link g e).2]
  change (b e).1.1 = j
  exact binary_unique (Ne.symm t) same

theorem Banks.touches (h : Banks b) (z : Union R C) (e : Strip R C) (x : DoublePins C) :
    meets b e x ↔ e.val = (mergedPins C x).1 := by
  constructor
  · rintro (rfl|rfl)
    · rw [h.left]
    · rw [h.right]
  intro eq
  have a := congrArg (fun e => (e,(mergedPins C x).2)) eq
  change (e.val,(mergedPins C x).2) = mergedPins C x at a
  cases t : (mergedPins C x).2
  · left
    rw [t] at a
    exact z.joint.inj (by rw [h.left,a])
  · right
    rw [t] at a
    exact z.joint.inj (by rw [h.right,a])

theorem Banks.mated (h : Banks b) (z : Union R C) (g : Pairing R C m) (x : DoublePins C) :
    m x = x ∨ ∃ e, joins b e x (m x) := by
  cases bit : R.keep (mergedPins C x).1
  · exact .inl (g.same bit)
  let e : Strip R C := ⟨_,bit,(z.joint.inside x).2⟩
  right
  refine ⟨e,?_⟩
  have w : meets b e x := (h.touches z e x).mpr rfl
  generalize e = a at w ⊢
  rcases w with rfl|rfl
  · rw [(h.link g a).1]; exact .inl rfl
  · rw [(h.link g a).2]; exact .inr rfl

abbrev Ledger (R : Panel p d r L) (C : Bool → Panel p d r L) :=
  Trace Bool (Window C) (DoublePins C) F (Strip R C)

structure Filed (t : Ledger R C) (m : DoublePins C → DoublePins C) : Prop where
  owner : t.owner = Sigma.fst
  hole : t.hole = window C
  last : Closing C t.last
  target : t.face = Union.face R C m
  pair : t.mate = m
  banks : Banks t.band

theorem assemble (z : Union R C) (g : Pairing R C m) :
    ∃ t : Ledger R C, Filed t m := by
  obtain ⟨last,cut⟩ := closing C
  obtain ⟨l,nd⟩ := z.register cut
  obtain ⟨b,s⟩ := z.banks
  have same := g.route_face R.page.region.rot R.page.region.classify R.page.region.labels
  exact ⟨⟨Sigma.fst,window C,last,Union.face R C m,hopBoth C,m,b,l,
      cut.back,fun _ _ => walk_circle _ _,same,s.mated z g,s.connected z g,nd⟩,
    rfl,rfl,cut,rfl,rfl,s⟩

end Reach.Tape
