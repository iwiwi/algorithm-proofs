module
public import Reach.PinWalk

@[expose] public section

/-! Prefix tables and the concrete splicing witness. -/
namespace Reach.Feed
open Flux Words Signs Contours Ribbons Tape

def sweep (b : Bool) : List Bool → List Bool
  | [] => [b]
  | x::l => b :: sweep (b ^^ x) l

theorem sweep_len (b : Bool) (l : List Bool) : (sweep b l).length = l.length+1 := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih => simp [sweep,ih]

theorem sweep_eq (b : Bool) (l : List Bool) (i : Nat) :
    (sweep b l).getD i (b ^^ parity l id) = (b ^^ accum l i) := by
  induction l generalizing b i with
  | nil => cases i <;> simp [sweep,List.getD_eq_getElem?_getD,accum,parity]
  | cons x l ih =>
    cases i with
    | zero => simp [sweep,first_zero,List.getD_eq_getElem?_getD]
    | succ i =>
      rw [sweep,Words.next,← Bool.xor_assoc,←ih]
      simp [List.getD_eq_getElem?_getD,parity]

def lookupBit (v : List Bool) :=
  let l := sweep false v
  let d := parity v id
  fun i => l.getD i d

def tabulate (c : Frame Nat) (v : Bool → List Bool) :=
  let a := lookupBit (v false)
  let b := lookupBit (v true)
  fun x => (if c.side x then b else a) (c.rank x)

theorem tabulate_eq (c : Frame Nat) (v : Bool → List Bool) :
    tabulate c v = switches c v := by
  funext x
  have h := sweep_eq false (v (c.side x)) (c.rank x)
  cases e : c.side x <;> simpa [tabulate,lookupBit,switches,e] using h

variable {H X F B E : Type} [DecidableEq F] [DecidableEq H] [DecidableEq B] [DecidableEq X]
    {g : Trace Bool H X F B}

def build (tab : Bool → List Arc) (names : List B) (A : B → List Arc)
    (w : Route g) (chunks : Bool → List (List X)) (c : Frame Nat) (f : Bool → F) (two : Bool) :=
  if two then
    let s := (path g f).result
    let v := reduced w s chunks
    let switch := tabulate c v
    (batch tab names A g s).map (flipArc switch)
  else reset false (batch tab names A g zero)

theorem build_eq (tab names A) (w : Route g) (chunks c f two) :
    build tab names A w chunks c f two = feed tab names A w chunks c f two := by
  simp only [build,feed,tabulate_eq]

variable [DecidableEq E] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}
    {M : E → Rel Nat} {base : Nat} {areas : Bool → Nat}
    {t : Ledger R C} {m : DoublePins C → DoublePins C}
    {w : Route t} {allow : Signal (Dart E)}

theorem splice_walk (z : Union R C) (k : Pairing R C m)
    (h : Filed t m) (w : Route t) (v : w.via = linkedAt z) :
    ∃ s : Splice w E, Tape.Ready s ∧ s.chunks = segments R C m := by
  have get := fill z k h w
  let s : Splice w E := ⟨Subtype.val,gap (oldSet C) (arcBoth C),
      fun j => Classical.choose (get j),segments R C m⟩
  have eq := read_one z k v s rfl rfl
  refine ⟨s,⟨rfl,rfl,fun j => (Classical.choose_spec (get j)).1,
      ⟨fun j => ?_,fun j => ?_⟩,fun on j => ?_⟩,rfl⟩
  · rw [← eq]; exact (Classical.choose_spec (get j)).2
  · rw [← eq]; exact (segments_ok k j).2.2
  · rw [h.target]
    exact k.exposed R.page.pins _ (R.page.choice.pair on j)

variable [DecidableEq (DoublePins C)] [DecidableEq (Window C)]

def incoming (z : Union R C) (w : Route t) (m : DoublePins C → DoublePins C)
    (tab : Bool → List Arc) (allow : Signal (Dart E)) :=
  build tab (Feed.links z) (fun b => Feed.read p allow b.val)
    w (segments R C m) R.page.view R.page.f R.page.two

theorem incoming_ok (z : Union R C) (k : Pairing R C m)
    (h : Filed t m) (v : w.via = linkedAt z) (o : Oriented p M) (fl : Flags p M allow)
    (space : Space R C M base areas) {tab : Bool → List Arc}
    (old : ∀ i, Holds p ((C i).entry M (areas i)) (tab i)) :
    Produced p R.page.view (R.entry M base) (incoming z w m tab allow) := by
  obtain ⟨s,a,e⟩ := splice_walk z k h w v
  obtain ⟨_,stage⟩ := physical_parts z h a o space
  have edges (b : Strip R C) : plain (graph (Feed.read p allow b.val)) = inter R C M b :=
    (source o fl).relation _
  unfold Panel.entry Panel.record Survey.record incoming
  rw [compiled z M areas,build_eq,←e]
  cases eq : R.page.two
  · exact disk stage old (complete z) edges (R.page.disk eq) _ _
  · obtain ⟨_,chart⟩ := R.page.chart eq
    exact annulus stage old (complete z) edges R.page.region.plane chart a.expand (a.exposed eq)

def bottom (R : Panel p d r L) (allow : Signal (Dart E)) :=
  reset false (R.edges.flatMap (Feed.read p allow))

theorem bottom_ok (o : Oriented p M) (fl : Flags p M allow)
    (flat : exactGradients p R.edges) (full : Full d L)
    (free : ∀ x, R.term x → x < base) :
    Produced p R.page.view (R.entry M base) (bottom R allow) := by
  have eq := Tape.trivial R.page flat full
  have a : InGraph (plain (separate (R.relation M))) p R.edges := by
    rw [plain_disks]; exact R.real o
  have c : Cert (separate (plain (separate (R.relation M)))) (graph (bottom R allow)) R.term := by
    change Cert _ (graph (reset false (R.direct (source o fl)))) _
    rw [plain_disks,clear_eq,direct_eq]
    exact Cert.identical (two_disks _) _
  obtain ⟨len,lim,cert,bill⟩ := Code.compress_bound (disk_geometry (R.page.disk eq) a) c free
  rw [plain_disks] at cert
  exact ⟨disk_record len lim (R.real o) cert eq,bill⟩

end Reach.Feed
