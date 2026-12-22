module
public import Reach.Origins

@[expose] public section

/-! A physical merge now requires only the two disjoint induced
regions with at least one interconnecting edge, child records, the
directions at real edges and private label reservations. -/
namespace Reach.Tape
open Flux Words Ribbons Contours
variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}
    {t : Ledger R C} {m : DoublePins C → DoublePins C}
    {w : Route t} {s : Splice w E} {M : E → Rel Nat} {base : Nat} {areas : Bool → Nat}

def Oriented (p : Ends Nat E) (M : E → Rel Nat) :=
  ∀ e x y, M e x y → joins p e x y

def Panel.relation (R : Panel p d r L) (M : E → Rel Nat) : Rel Nat :=
  fun x y => ∃ e, R.keep e = true ∧ M e x y

def Panel.entry (R : Panel p d r L) (M : E → Rel Nat) (base : Nat) :=
  R.record (R.relation M) base

def front (C : Bool → Panel p d r L) (x : Nat) := ∃ i, (C i).term x

def inter (R : Panel p d r L) (C : Bool → Panel p d r L) (M : E → Rel Nat) :
    Strip R C → Rel Nat := fun b => M b.val

def saved (C : Bool → Panel p d r L) (M : E → Rel Nat) (areas : Bool → Nat) :=
  fun i => (C i).entry M (areas i)

structure Space (R : Panel p d r L) (C : Bool → Panel p d r L)
    (M : E → Rel Nat) (base : Nat) (areas : Bool → Nat) : Prop where
  separate : separateSpaces (saved C M areas)
  old : ∀ i x, front C x → x < areas i
  fresh : ∀ x, R.term x → x < base

theorem Panel.located (R : Panel p d r L) (o : Oriented p M) :
    supports (R.relation M) R.openSet := by
  rintro x y ⟨e,a,t⟩
  obtain ⟨b,c⟩ := (R.edgeEnds e).mp a
  rcases o _ _ _ t with h|h
  · rw [h] at b c; exact ⟨b,c⟩
  · rw [h] at b c; exact ⟨c,b⟩

theorem Panel.real (R : Panel p d r L) (o : Oriented p M) :
    InGraph (R.relation M) p R.edges :=
  fun _ _ ⟨e,h,t⟩ => ⟨e,List.mem_filter.mpr ⟨R.page.region.labels _,h⟩,o _ _ _ t⟩

theorem front_of_pin (x : DoublePins C) : front C (site p (mergedPins C x)) :=
  ⟨x.1,x.2,rfl⟩

theorem Union.reserve (z : Union R C) {v : Nat} (q : R.term v) : front C v := by
  obtain ⟨x,rfl⟩ := q
  have off : oldSet C (R.port x).1 = false := by
    cases eq : oldSet C (R.port x).1
    · rfl
    · have bad := (R.cut x).symm.trans (z.includeEdge _ eq)
      contradiction
  obtain ⟨y,h⟩ := (z.joint.labels _).mpr ⟨R.active x,off⟩
  have t := front_of_pin y
  rw [h] at t
  exact t

theorem attach (h : Filed t m) (a : Ready s) (o : Oriented p M) :
    Attach p s.link (front C) (inter R C M) := by
  refine ⟨fun b x y e => by rw [a.strips]; exact o _ x y e,?_⟩
  intro b x y e
  have f := front_of_pin (t.band b).1
  have g := front_of_pin (t.band b).2
  rw [h.banks.left] at f
  rw [h.banks.right] at g
  change front C (p b.val).1 at f
  change front C (p b.val).2 at g
  rcases o b.val x y e with q|q
  · rw [q] at f g; exact ⟨f,g⟩
  · rw [q] at f g; exact ⟨g,f⟩

theorem physical_parts (z : Union R C) (h : Filed t m) (a : Ready s)
    (o : Oriented p M) (space : Space R C M base areas) :
    ∃ b : Partition s R.edges, Stage p b (fun i => (C i).openSet) (inter R C M)
      (saved C M areas) (front C) R.term base := by
  obtain ⟨b,e,f⟩ := divide z h a
  refine ⟨b,?_,space.separate,fun i _ t => ⟨i,t⟩,fun i j x l r => .inl (z.disjoint i j x l r),
    attach h a o,fun _ => z.reserve,space.fresh⟩
  intro i
  refine ⟨e i,(C i).located o,?_,space.old i,?_,distinct_windows h i,transfer z h a i⟩
  · rintro x ⟨j,m⟩ l
    obtain rfl := z.disjoint j i _ ((C j).contains m) l
    exact m
  · intro w q
    rw [f] at q
    exact ⟨_,q,List.Perm.refl _⟩

theorem compiled (z : Union R C) (M : E → Rel Nat) (areas : Bool → Nat) :
    R.relation M = parent (saved C M areas) (inter R C M) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨e,t,a⟩
    cases bit : oldSet C e
    · exact .inr ⟨⟨e,t,bit⟩,a⟩
    obtain ⟨i,k⟩ := (old_hit C e).mp bit
    exact .inl ⟨i,e,k,a⟩
  · rintro (⟨i,e,k,h⟩|⟨b,h⟩)
    · exact ⟨e,z.includeEdge _ ((old_hit _ _).mpr ⟨i,k⟩),h⟩
    · exact ⟨_,b.property.1,h⟩

variable [DecidableEq E]

theorem combine (z : Union R C) (o : Oriented p M) (space : Space R C M base areas)
    (old : ∀ i, Built p ((C i).entry M (areas i))) : Built p (R.entry M base) := by
  classical
  obtain ⟨m,g⟩ := z.joinMate
  obtain ⟨t,h⟩ := assemble z g
  obtain ⟨w,v⟩ := route z h
  obtain ⟨s,a⟩ := splice z g h w v
  obtain ⟨_,stage⟩ := physical_parts z h a o space
  unfold Panel.entry Panel.record Survey.record
  rw [compiled z M areas]
  cases e : R.page.two
  · exact .disk stage old (R.page.disk e)
  · obtain ⟨_,chart⟩ := R.page.chart e
    exact .both stage old R.page.region.plane chart a.expand (a.exposed e)

theorem rebuild (z : Union R C) (o : Oriented p M) (space : Space R C M base areas)
    (out : Bool → List Arc) (old : ∀ i, Holds p ((C i).entry M (areas i)) (out i)) :
    ∃ fresh, Holds p (R.entry M base) fresh :=
  realize (combine z o space (fun i => .existing (old i)))

end Reach.Tape
