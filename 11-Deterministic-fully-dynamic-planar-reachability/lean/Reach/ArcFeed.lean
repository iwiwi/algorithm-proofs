module
public import Reach.Connector
public import Reach.PathBits

@[expose] public section

/-! A concrete signed list for a binary panel merge. The inventory of
crossings comes from the left child. No list of internal arcs is traversed. -/
namespace Reach.Feed
open Flux Signs Words Contours Ribbons Tape
variable {E F H B X : Type}

def reset (b : Bool) (l : List Arc) :=
  l.map (fun a => (a.1,a.2.1,b))

theorem reset_eq (b : Bool) (l : List Arc) :
    graph (reset b l) = Ribbons.bridge (plain (graph l)) b := by
  funext x y
  apply propext
  rw [Ribbons.bridge,Sparse.proj]
  constructor
  · intro m
    obtain ⟨⟨u,v,t⟩,a,e⟩ := List.mem_map.mp m
    simp at e
    obtain ⟨rfl,rfl,z⟩ := e
    exact ⟨⟨t,a⟩,z.symm⟩
  rintro ⟨⟨t,a⟩,e⟩
  exact List.mem_map.mpr ⟨(_,_,t),a,by simp [e]⟩

theorem clear_eq (l : List Arc) : graph (reset false l) = separate (plain (graph l)) := by
  rw [reset_eq]
  funext x y
  simp [Ribbons.bridge,separate]

def flipArc (f : Signal Nat) (a : Arc) : Arc :=
  (a.1,a.2.1,a.2.2 ^^ f a.1 ^^ f a.2.1)

theorem flipped (f : Signal Nat) (l : List Arc) :
    graph (l.map (flipArc f)) = gauge f (graph l) := by
  funext x y
  apply propext
  have xor (a b c d z : Bool) :
      (z ^^ c ^^ d) = (a ^^ b) ↔ z = ((a ^^ c) ^^ (b ^^ d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases z <;> decide
  constructor
  · intro m
    obtain ⟨⟨u,v,t⟩,a,e⟩ := List.mem_map.mp m
    simp only [flipArc,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,z⟩ := e
    rw [(xor _ _ _ _ _).mp z] at a
    exact a
  intro m
  exact List.mem_map.mpr ⟨(_,_,_),m,Prod.ext rfl (Prod.ext rfl
    ((xor x.2 y.2 (f x.1) (f y.1) _).mpr rfl))⟩

def read (p : Ends Nat E) (allow : Signal (Dart E)) (e : E) : List Arc :=
  (if allow (e,false) then [((p e).1,(p e).2,false)] else []) ++
  (if allow (e,true) then [((p e).2,(p e).1,false)] else [])

def Flags (p : Ends Nat E) (M : E → Rel Nat) (allow : Signal (Dart E)) :=
  ∀ e b, allow (e,b) = true ↔ M e (site p (e,b)) (site p (twin (e,b)))

variable {p : Ends Nat E} {M : E → Rel Nat} {allow : Signal (Dart E)}

theorem flags (p : Ends Nat E) (M : E → Rel Nat) : ∃ allow, Flags p M allow := by
  classical
  exact ⟨fun a => decide (M a.1 (site p a) (site p (twin a))),fun e b => decide_eq_true_iff⟩

def source (o : Oriented p M) (h : Flags p M allow) : Sources p M where
  arcs := read p allow
  pair := by intro e; unfold read; split <;> split <;> simp
  direction := o
  relation := by
    intro e
    funext x y
    apply propext
    rw [Sparse.proj]
    constructor
    · rintro ⟨b,m⟩
      rcases List.mem_append.mp m with u|u
      · split at u
        · rename_i t; simp at u; rw [u.1,u.2.1]; exact (h e false).mp t
        contradiction
      · split at u
        · rename_i t; simp at u; rw [u.1,u.2.1]; exact (h e true).mp t
        contradiction
    intro a
    refine ⟨false,List.mem_append.mpr ?_⟩
    rcases o _ _ _ a with u|u
    · have t := (h e false).mpr (by simpa [site,twin,u])
      left; simp [t,u]
    · have t := (h e true).mpr (by simpa [site,twin,u])
      right; simp [t,u]

variable [DecidableEq F] {d : Ends F E} {r : Dart E → Dart E} {L : List E}
  {R : Panel p d r L} {C : Bool → Panel p d r L}

def links (z : Union R C) : List (Strip R C) :=
  (connectors R C).attach.map (fun a => ⟨a.val,(connector_eq z _).mp a.property⟩)

theorem link_count (z : Union R C) : (links z).length ≤ (C false).count := by
  simpa [links] using connector_count R C

theorem complete (z : Union R C) (b : Strip R C) : b ∈ links z :=
  List.mem_map.mpr ⟨⟨b.val,(connector_eq z _).mpr b.property⟩,List.mem_attach _ _,rfl⟩

variable {g : Trace Bool H X F B}

def selected (g : Trace Bool H X F B) (s : Signal (Sum B H)) (i : Bool) :=
  g.labels.any fun e => match e with
    | .inl _ => false
    | .inr h => decide (g.owner h = i) && s e

omit [DecidableEq F] in
theorem picks (g : Trace Bool H X F B) (s : Signal (Sum B H)) (i : Bool) :
    selected g s i = true ↔ ∃ h, Picks g s i h := by
  rw [selected,List.any_eq_true]
  constructor
  · rintro ⟨b|h,_,v⟩
    · contradiction
    exact ⟨h,by simpa [Picks] using v⟩
  rintro ⟨h,e,t⟩
  exact ⟨.inr h,g.names.all _,by simp [e,t]⟩

def offerList (take : Bool) (l : List Arc) := if take then l else reset false l

def batch (tab : Bool → List Arc) (names : List B) (A : B → List Arc)
    (g : Trace Bool H X F B) (s : Signal (Sum B H)) :=
  offerList (selected g s false) (tab false) ++ offerList (selected g s true) (tab true) ++
    names.flatMap (fun b => reset (s (.inl b)) (A b))

omit [DecidableEq F] in
theorem batch_eq {tab : Bool → List Arc} {names : List B} {A : B → List Arc}
    {N : B → Rel Nat} {Q : Bool → Net Nat} {s : Signal (Sum B H)}
    (cover : ∀ b, b ∈ names) (edge : ∀ b, plain (graph (A b)) = N b)
    (given : ∀ i, Q i = graph (offerList (selected g s i) (tab i))) :
    graph (batch tab names A g s) = join (parts Q N (fun b => s (.inl b))) := by
  funext x y
  apply propext
  rw [graph,batch,List.mem_append,List.mem_append,List.mem_flatMap]
  constructor
  · rintro ((a|a)|⟨b,_,a⟩)
    · exact ⟨.inl false,by rw [parts,given]; exact a⟩
    · exact ⟨.inl true,by rw [parts,given]; exact a⟩
    · exact ⟨.inr b,by rw [parts,←edge,←reset_eq]; exact a⟩
  rintro ⟨i|b,a⟩
  · rw [parts,given] at a
    cases i
    · exact .inl (.inl a)
    · exact .inl (.inr a)
  rw [parts,←edge,←reset_eq] at a
  exact .inr ⟨b,cover b,a⟩

variable [DecidableEq H] [DecidableEq B]

def path (g : Trace Bool H X F B) (f : Bool → F) :=
  Trail.search (wires g) g.labels (.inl (f false)) (.inl (f true))

theorem solution {f : Bool → F} (exposed : ∀ j, ∃ x, g.face x = f j) :
    Solution g f (path g f).result ∧ (path g f).work ≤ 1+4*g.labels.length := by
  have p : Path (travel g) (.inl (f false)) (.inl (f true)) := by
    obtain ⟨x,h⟩ := exposed false
    obtain ⟨y,k⟩ := exposed true
    rw [← h,← k]
    exact between g x y
  obtain ⟨b,w⟩ := Trail.correct g.names.unique p
  exact ⟨⟨fun i => pair (b.interior (.inr i) (by simp) (by simp)),b.balance⟩,w⟩

variable [DecidableEq X] {w : Route g}

def feed (tab : Bool → List Arc) (names : List B) (A : B → List Arc)
    (w : Route g) (chunks : Bool → List (List X)) (c : Frame Nat) (f : Bool → F) (two : Bool) :=
  if two then
    let s := (path g f).result
    let v := reduced w s chunks
    (batch tab names A g s).map (flipArc (switches c v))
  else reset false (batch tab names A g zero)

theorem length_bound (tab : Bool → List Arc) (names : List B) (A : B → List Arc)
    (short : ∀ b, (A b).length ≤ 2) (w : Route g) (chunks : Bool → List (List X))
    (c : Frame Nat) (f : Bool → F) (two : Bool) :
    (feed tab names A w chunks c f two).length ≤
      (tab false).length + (tab true).length + 2*names.length := by
  have len (b l) : (offerList b l).length = l.length := by
    cases b <;> simp [offerList,reset]
  have bound (s : Signal (Sum B H)) :
      (batch tab names A g s).length ≤ (tab false).length + (tab true).length + 2*names.length := by
    simp only [batch,List.length_append,len]
    exact Nat.add_le_add_left (flat_bound _ _ 2 (by simp [reset,short])) _
  cases two <;> simp only [feed,ite_true,ite_false,Bool.false_eq_true,reset,List.length_map] <;>
    apply bound

end Reach.Feed
