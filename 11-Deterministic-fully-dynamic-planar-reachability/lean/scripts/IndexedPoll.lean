module
public import Reach.ReplayStream

@[expose] public section

/-! Test-only indexing of the native stream. All tables are built here
from the raw input. The proof compares literal outputs for every command
list, including the initial graph and the phase reset case. -/

namespace IndexedPoll
open Reach Alg Process Bracket Rails
variable {n a b k i h d : Nat} {S : Foil.Sheet} {T : Foil.Tags}
  {B P : List Nat} {L : List Cmd} {f : Flux.Signal Nat} {Z : Overlay}


section Drawing
open LR DF

def spans (R : List Arm) (L : List Leaf) : List Row :=
  let A := Range.index holdIndex false ht L
  let B := Range.index holdIndex true ht L
  let T : List Span := R.map fun a =>
    let l := (Range.seek holdIndex false ht A a).getD (0,0,gate a)
    let u := (Range.seek holdIndex true ht B a).getD (0,0,0)
    (a,ht l,ht u,ident u)
  let K := Range.index rivalIndex false lo T
  T.map fun t => (t,lo ((Range.seek rivalIndex false lo K t).getD (t.1,gate t.1,0,0)))

theorem spans_eq (R L) : spans R L = LR.rows R L := rfl

def drawing (n : Nat) (E : Arcs) : Foil.Sheet :=
  let W := List.range (n+2)
  let A := visit E W
  let L := tableE A E
  let R := spans (tableB A E) L
  let S := Replay.labels R L
  let offsets := R.map fun a => (LR.name a.1.1,rankKey S a)
  let B := Replay.later A E W (table offsets)
  let T := Replay.search E (sources A W)
  let k := clockRank A B S (stems A E)
  let P := Replay.cycleTable A E T k
  let G := Wheel.draw (Wheel.needles P E)
  let D := Apex.index G
  (uniques (Foil.numbers G)).map (fun x => (D.get x).getD (0,0,0,0,0,0))

theorem drawing_eq (n E) : drawing n E = Replay.sheet n E := by
  simp only [drawing,spans_eq,Replay.sheet,Replay.projection,Replay.info]

end Drawing


section Switch
open Bay

theorem empty_sign : Hub.sign Tree.tip = fun _ => false := by
  funext i
  simp [Hub.sign, Tree.tip_get]

theorem no_flip {v : List Contours.Arc} (p : passes v .tip = true) :
    Hub.sign (Replay.check v) = Hub.sign .tip := by
  have z := solves_iff.mp ((passes_iff _).mp p)
  rw [empty_sign] at z
  rw [Replay.check_eq,empty_sign]
  funext x
  unfold eqns Hub.sign Hub.run
  cases e : (Wave.search _ _).get (Hub.address (x,false)) with
  | none => rfl
  | some b =>
    obtain ⟨s,h,w⟩ := Wave.search_sound e
    obtain ⟨y,_,l⟩ := List.mem_flatMap.mp h
    have target : Hub.val (fun _ => false) (x,false) := rfl
    rcases List.mem_cons.mp l with t|t
    · exact congrArg Prod.snd t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp t)
    have h := (z.propagate (Hub.connected.mp w)).mpr target
    cases h


def short (P : Replay.Chart) (S : Sheet) : Clamp :=
  let D := Replay.chart S
  let l := Replay.equations P D false S
  if passes l .tip then (false,.tip) else Replay.clamp P S

theorem short_ok (P S) :
    (short P S).1 = (Replay.clamp P S).1 ∧
    Hub.sign (short P S).2 = Hub.sign (Replay.clamp P S).2 := by
  unfold short
  dsimp only
  split
  · rename_i h
    have z := no_flip h
    have t : passes (Replay.equations P (Replay.chart S) false S)
        (Replay.check (Replay.equations P (Replay.chart S) false S)) = true := by
      unfold passes
      rw [z]
      exact h
    simp only [Replay.clamp,t,ite_true,z,eq_self,and_self]
  exact ⟨rfl,rfl⟩

def optPlan (N M : Tree Nat) (leaf : Bool) (R : Foil.Sheet) : Plan :=
  let L := slice N R
  let P := Replay.chart L
  ((seatsOf L),(strips N M leaf R).map fun t =>
     (t.1,src t,dst t,Replay.spot P t),
    if leaf then [] else (down R M).map fun i => (i,short P (Rails.sheet R.reverse M i)))

theorem forge_eq (c N M leaf R f A q) :
    Replay.forge c (optPlan N M leaf R) f A q =
    Replay.forge c (Replay.inventory N M leaf R) f A q := by
  cases leaf <;> simp only [Replay.forge,optPlan,Replay.inventory, Weld.input, task,
    List.map_map,Function.comp_def,Weld.shifted,Sockets.adapt,
    (short_ok _ _).1,(short_ok _ _).2,ite_true,ite_false,Bool.false_eq_true]

end Switch

structure Level where
  N : Tree Nat
  M : Tree Nat
  clusters : Tree (List Foil.Row)
  allIds : List Nat
  high : List Nat

abbrev Layers := Nat → Level

def count (T : Foil.Tags) (clusters : Tree (List Foil.Row)) (i : Nat) :=
  ((clusters.bucket i).filter (flagged T)).length

def frame (S : Foil.Sheet) (T : Foil.Tags) (a k : Nat) : Level :=
  let N := here S T k
  let M := prev S T k
  let C := assign N S
  let G := group C
  let I := keys C
  ⟨N,M,G,I,I.filter fun i => decide (a+1 ≤ count T G i)⟩

def levels (S T a d) := keyed (List.range d) (frame S T a)

def lookup (S T a d) (D : Tree Level) (k : Nat) :=
  if k < d then
    match D.get k with
    | some l => l
    | none => frame S T a k
  else frame S T a k

theorem lookup_eq (S T a d) :
    lookup S T a d (levels S T a d) = frame S T a := by
  funext k
  unfold lookup levels
  split
  · rename_i h
    rw [key_read (List.mem_range.mpr h)]
  rfl

def directory (V : Layers) (d : Nat) : Replay.Book :=
  keyed (List.range d) fun k =>
    let l := V k
    keyed l.allIds fun i =>
      let r := l.clusters.bucket i
      (Replay.inventory l.N l.M (decide (k=0)) r,Bay.borders (slice l.N r))

theorem directory_eq (S T a d) :
    directory (frame S T a) d = Replay.book S T d := rfl


def fastDir (V : Layers) (d : Nat) : Replay.Book :=
  keyed (List.range d) fun k =>
    let l := V k
    keyed l.allIds fun i =>
      let r := l.clusters.bucket i
      (optPlan l.N l.M (decide (k=0)) r,Bay.borders (slice l.N r))

abbrev Reader := Nat → Nat → Flux.Signal Nat → List Nat → (Nat → Relay.Entry) → Relay.Entry

def serve (D : Replay.Book) (k i : Nat) (f : Flux.Signal Nat) (A : List Nat)
    (q : Nat → Relay.Entry) : Relay.Entry :=
  match ((D.get k).getD .tip).get i with
  | none => Relay.null
  | some z => Replay.forge (Tape.frame (Bay.take z.2)) z.1 f A q

theorem key_miss {Y : Type} {l : List Nat} {op : Nat → Y} (m : i ∉ l) :
    (keyed l op).get i = none := by
  apply table_spec
  intro y
  constructor
  · intro h
    obtain ⟨x,p,t⟩ := List.mem_map.mp h
    cases t
    contradiction
  intro t
  contradiction

theorem serve_eq (V d) : serve (fastDir V d) = serve (directory V d) := by
  funext k i f A q
  unfold serve fastDir directory
  by_cases h : k ∈ List.range d
  · rw [key_read h,key_read h,Option.getD_some,Option.getD_some]
    by_cases j : i ∈ (V k).allIds
    · rw [key_read j,key_read j]
      exact forge_eq ..
    rw [key_miss j,key_miss j]
  rw [key_miss h,key_miss h]

def membersAt (l : Level) (B : List Nat) (i : Nat) :=
  B.filter fun x => decide (atId l.N x = i)

def localTest (T : Foil.Tags) (l : Level) (B : List Nat) (a b k i : Nat) :=
  decide (count T l.clusters i ≤ a) &&
    (decide (k=0) || decide ((membersAt l B i).length ≤ b))

def select (T : Foil.Tags) (V : Layers) (B P : List Nat) (a b k : Nat) :=
  let l := V k
  uniques ((P.map (atId l.N)).filter (localTest T l B a b k))

theorem select_eq (S T B P a b) :
    select T (frame S T a) B P a b =
      fun k => uniques (targets S T B P a b k) := rfl

def job (f : Flux.Signal Nat) (B : List Nat) (D : Reader) (Z : Overlay)
    (l : Level) (k i : Nat) :=
  D k i f ((uniques (membersAt l B i)).map center) (Rails.read .tip Z (k-1))

def fill (V : Layers) (f : Flux.Signal Nat) (B : List Nat) (D : Reader)
    (J : Nat → List Nat) (Z : Overlay) : Nat → Overlay
  | 0 => Z
  | k+1 =>
    let z := fill V f B D J Z k
    let l := V k
    let jobs := (J k).map fun i => (pair k i,job f B D z l k i)
    jobs.foldl Tree.save z

theorem fill_eq (S T a f B D J Z d) :
    fill (frame S T a) f B (serve D) J Z d = Replay.fill S T f B D J Z d := by
  induction d with
  | zero => rfl
  | succ k ih =>
    rw [fill,ih]
    rfl


def parents (l : Level) (b : Nat) (B : List Nat) :=
  let visits := B.map fun x => (atId l.N x,x)
  let crowded := (keys visits).filter fun i => decide (b+1 ≤ (membersAt l B i).length)
  uniques (l.high ++ crowded)

def frontier (T : Foil.Tags) (V : Layers) (a b h : Nat) (B : List Nat) (k : Nat) :=
  let l := V k
  let cand :=
    if k = h then l.allIds else
      let higher := V (k+1)
      uniques ((parents higher b B).flatMap fun i =>
        down (higher.clusters.bucket i) higher.M)
  (cand.filter (localTest T l B a b k)).map fun i => (k,i)

def network (T : Foil.Tags) (V : Layers) (Z : Overlay)
    (f : Flux.Signal Nat) (a b h : Nat) (B : List Nat) :=
  let rows := (List.range (h+1)).flatMap (frontier T V a b h B)
  let tips := rows.flatMap fun z =>
    let l := V z.1
    rim l.N (l.clusters.bucket z.2)
  let connectors := Weld.issued f (tips.map crossingCard)
  let values := rows.map fun z => Rails.read .tip Z z.1 z.2
  Relay.network connectors values

theorem frontier_eq (S T a b h B) :
    frontier T (frame S T a) a b h B = slotsAt S T a b h B := rfl

theorem network_eq (S T Z f a b h B) :
    network T (frame S T a) Z f a b h B = exposedGraph .tip Z f S T a b h B := rfl

def address (G : Tree (List Nat)) (x : Nat) := DF.addr (x,(G.bucket x).headD 0)
def ports (G : Tree (List Nat)) (u : Cmd) :=
  [address G u.2.1,address G u.2.2]
def pins (G : Tree (List Nat)) (L : List Cmd) := L.flatMap (ports G)

structure Data where
  c : Replay.Scene
  V : Layers
  G : Tree (List Nat)
  H : Reader

def prepared (c : Replay.Scene) : Data :=
  ⟨{c with D := .tip}, frame c.S c.T (Poll.period c.n), group c.E, serve c.D⟩

def newData (n : Nat) (A : Arcs) : Data :=
  let E := Replay.links n A
  let S := drawing n E
  let T := Replay.marks S (Poll.period n)
  let h := Replay.limit n S T
  let a := Poll.period n
  let t := levels S T a (h+1)
  let V := lookup S T a (h+1) t
  let D := fastDir V (h+1)
  ⟨⟨n,A,E,S,T,h,.tip⟩,V,group E,serve D⟩

theorem newData_eq (n A) :
    newData n A = prepared (Replay.startScene n A) := by
  simp only [newData,drawing_eq,lookup_eq,serve_eq,directory_eq]
  rfl

def Data.start (D : Data) :=
  fill D.V (D.c.mask []) [] D.H (fun k => (D.V k).allIds) .tip (D.c.h+1)

theorem start_eq (c : Replay.Scene) : (prepared c).start = c.initial := by
  rw [Data.start,prepared]
  simp only [fill_eq]
  rfl

def Data.patch (D : Data) (Z : Overlay) (L : List Cmd) (u : Cmd) :=
  let B := pins D.G (u::L)
  let J := select D.c.T D.V B (D.c.impact u) (Poll.period D.c.n) (Poll.eighth D.c.n)
  fill D.V (D.c.mask (u::L)) B D.H J Z (D.c.h+1)

theorem patch_eq (c : Replay.Scene) (Z L u) :
    (prepared c).patch Z L u = c.patch Z L u := by
  simp only [Data.patch,prepared,fill_eq,select_eq]
  rfl

def Data.query (D : Data) (Z : Overlay) (L : List Cmd) (u : Cmd) :=
  let w := D.patch Z L u
  let c := D.c
  let B := pins D.G (u::L)
  let exposed := network c.T D.V w (c.mask (u::L)) (Poll.period c.n)
    (Poll.eighth c.n) c.h B
  let extra := (Poll.extra (u::L)).map fun e =>
    (center (address D.G e.1),center (address D.G e.2))
  Replay.scan (Replay.visits (exposed ++ extra) (center (address D.G u.2.1)))
    (center (address D.G u.2.2))

theorem query_eq (c : Replay.Scene) (Z L u) :
    (prepared c).query Z L u = c.query Z L u := by
  rw [Data.query,patch_eq]
  simp only [prepared,network_eq]
  rfl


structure Engine where
  D : Data
  L : List Cmd
  Z : Overlay

def indexed (M : Replay.Engine) : Engine := ⟨prepared M.c,M.L,M.Z⟩

def init (n : Nat) (A : Arcs) : Engine :=
  let D := newData n A
  ⟨D,[],D.start⟩

def applyCmd (M : Engine) (u : Cmd) : Engine × Option Bool :=
  if u.1 = 3 then (M,some (M.D.query M.Z M.L u))
  else if M.L.length+1 = Poll.period M.D.c.n then
    (init M.D.c.n (Process.replay M.D.c.A (u::M.L)),none)
  else (⟨M.D,u::M.L,M.D.patch M.Z M.L u⟩,none)

def runCommands (M : Engine) : List Cmd → List (Option Bool)
  | [] => []
  | u::l =>
    let next := applyCmd M u
    next.2 :: runCommands next.1 l

theorem init_eq (n A) : init n A = indexed (Replay.init n A) := by
  simp only [init,newData_eq,start_eq]
  rfl

theorem apply_eq (M : Replay.Engine) (u : Cmd) :
    applyCmd (indexed M) u =
      (indexed (Replay.applyCmd M u).1,(Replay.applyCmd M u).2) := by
  unfold applyCmd Replay.applyCmd
  cases M with
  | mk c L Z =>
    simp only [indexed,query_eq,patch_eq]
    split
    · rfl
    simp only [prepared]
    by_cases reset : L.length + 1 = Poll.period c.n
    · simp only [reset, ite_true, init_eq] <;> rfl
    · simp only [reset, ite_false] <;> rfl

theorem commands_eq (M : Replay.Engine) (L : List Cmd) :
    runCommands (indexed M) L = Replay.runCommands M L := by
  induction L generalizing M with
  | nil => rfl
  | cons u l ih =>
    rw [runCommands,apply_eq,Replay.runCommands]
    exact congrArg (List.cons (Replay.applyCmd M u).2) (ih _)

theorem raw_eq (n : Nat) (A : Arcs) (L : List Cmd) :
    runCommands (init n A) L = Replay.runCommands (Replay.init n A) L := by
  rw [init_eq,commands_eq]

theorem legal_answers {L : List (Fin n × Fin n)} (d : L.Nodup)
    (z : Model.planar (Model.inputGraph L)) (ops : List (Model.Op n))
    (a : Model.admissible (Model.inputGraph L) ops) :
    Replay.matchesAll (Model.inputGraph L) ops
      (runCommands (init n (Word.raw L)) (ops.map showOp)) := by
  rw [raw_eq]
  exact Replay.native_stream d z ops a

end IndexedPoll

#check IndexedPoll.spans_eq
#print axioms IndexedPoll.spans_eq
#check IndexedPoll.drawing_eq
#print axioms IndexedPoll.drawing_eq
#check IndexedPoll.empty_sign
#print axioms IndexedPoll.empty_sign
#check IndexedPoll.no_flip
#print axioms IndexedPoll.no_flip
#check IndexedPoll.short_ok
#print axioms IndexedPoll.short_ok
#check IndexedPoll.forge_eq
#print axioms IndexedPoll.forge_eq
#check IndexedPoll.lookup_eq
#print axioms IndexedPoll.lookup_eq
#check IndexedPoll.directory_eq
#print axioms IndexedPoll.directory_eq
#check IndexedPoll.key_miss
#print axioms IndexedPoll.key_miss
#check IndexedPoll.serve_eq
#print axioms IndexedPoll.serve_eq
#check IndexedPoll.select_eq
#print axioms IndexedPoll.select_eq
#check IndexedPoll.fill_eq
#print axioms IndexedPoll.fill_eq
#check IndexedPoll.frontier_eq
#print axioms IndexedPoll.frontier_eq
#check IndexedPoll.network_eq
#print axioms IndexedPoll.network_eq
#check IndexedPoll.newData_eq
#print axioms IndexedPoll.newData_eq
#check IndexedPoll.start_eq
#print axioms IndexedPoll.start_eq
#check IndexedPoll.patch_eq
#print axioms IndexedPoll.patch_eq
#check IndexedPoll.query_eq
#print axioms IndexedPoll.query_eq
#check IndexedPoll.init_eq
#print axioms IndexedPoll.init_eq
#check IndexedPoll.apply_eq
#print axioms IndexedPoll.apply_eq
#check IndexedPoll.commands_eq
#print axioms IndexedPoll.commands_eq
#check IndexedPoll.raw_eq
#print axioms IndexedPoll.raw_eq
#check IndexedPoll.legal_answers
#print axioms IndexedPoll.legal_answers
