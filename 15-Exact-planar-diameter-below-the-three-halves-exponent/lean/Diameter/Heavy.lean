module

public import Diameter.ShortIncrements

@[expose] public section

/-!
# The data of one heavy anchor

The work on representatives is separate from the work on all ranks.
Code tables map ranks to mass bins without evaluating a long sum
during a query.
-/

namespace Diameter.Cuts.Frame

open Window Envelope Names Minima Meter

structure Scale where
  macroWidth : Nat
  steps : Nat
  names : Nat
  cap : Nat
  barrier : Nat
  span : Nat
  micro : Nat
  innerCap : Nat
  inner : Nat
  extent : Nat

namespace Scale

def bands (s : Scale) := binCount s.cap s.barrier s.innerCap s.inner
def options (s : Scale) := s.barrier + s.macroWidth/s.span + s.inner*s.names

end Scale

structure Heavy (X U : Type) {b m n : Nat} (c : Cuts b m) (d : Cuts b n) where
  cuts : Frame c d
  index : Fin m
  targets : Targets X
  localSheet : Sheet X
  weights : Sheet U
  fine : Sheets U n
  gaps : Gaps
  scale : Scale

namespace Heavy

variable {X U : Type} {b m n : Nat} {c : Cuts b m} {d : Cuts b n} (q : Heavy X U c d)

abbrev I := c.segment q.index
abbrev K (z : Nat) := q.cuts.intervalAt q.index z
abbrev block (z : Nat) := q.cuts.smallAt q.index z

def id (z r : Nat) := q.scale.names*z+r
def position (j : Nat) := j/q.scale.names
def numberAt (j : Nat) := j%q.scale.names
def active (j : Nat) :=
  decide (q.numberAt j < (q.fine (q.block (q.position j))).count)
def subquery (j : Nat) := q.cuts.recipe q.index q.fine (q.position j) (q.numberAt j)
def ids := q.scale.names*c.len q.index
def corrections := table q.localSheet q.subquery q.ids
def minima := Frame.minima c q.index q.localSheet q.weights
def homeTable := codes q.localSheet q.scale.cap q.scale.barrier
  q.scale.innerCap q.scale.inner q.gaps.short q.gaps.near

def view (x : X) (z : Nat) :=
  let t := q.localSheet.code x
  t.initial + q.localSheet.value t.tag z

def home (a : Array Nat) (j : Nat) :=
  seat q.localSheet q.scale.cap q.scale.barrier q.scale.innerCap q.scale.inner a (q.targets.get j)

def stamp (i j k : Nat) : Meter Nat :=
  let u := moved q.view (q.targets.get i) (q.targets.get j)
  let o := Window.number u q.gaps.short q.gaps.long q.gaps.near q.scale.barrier q.scale.names (q.K (q.position k))
    (q.numberAt k)
  ⟨o,40+64*q.gaps.short.length+64*q.gaps.near.length+32*q.gaps.long.length⟩

def plan (a : Array Nat) (corr : Matrix) : Plan where
  bins := q.scale.bands
  ids := q.ids
  slots := q.scale.options
  home := q.home a
  live := q.active
  norm k j := value q.localSheet corr k (q.targets.get j)
  stamp := q.stamp

def P := q.plan q.homeTable.out q.corrections.out

def coordinate (u : U) (j : Nat) (v : Matrix) :=
  winner q.localSheet v (q.weights.code u).tag (q.targets.get j)

def offset (z : Nat) := (q.block z).val - (q.block 0).val

def offer (a : Array Nat) (v : Matrix) (u : U) (j : Nat) : Meter Plan.Request :=
  let z := q.coordinate u j v
  let hit := (q.fine (q.block z)).code u
  ⟨⟨(q.home a j).val+q.offset z,q.id (q.K z).lo hit.tag,hit.initial⟩,52⟩

def build : Meter (Program U) :=
  let z := q.minima
  let a := q.homeTable
  let p := q.corrections
  ⟨⟨q.plan a.out p.out,q.offer a.out z.out,q.scale.bands + q.scale.steps⟩,z.work+a.work+p.work+12⟩

def price (w : Scale) := 40+128*w.macroWidth+32*(w.macroWidth/w.span)

def fixed (q : Heavy X U c d) :=
  Minima.fee q.weights.count q.localSheet.count (c.len q.index)+
  (1+(18+16*q.gaps.short.length+16*q.gaps.near.length+3)*q.localSheet.count)+
  Minima.fee q.ids q.localSheet.count (c.len q.index)+12

theorem build_work : q.build.work ≤ q.fixed :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (min_cost ..) (codes_work ..))
    (table_work q.subquery (fun _ _ => q.cuts.fits ..) (Nat.le_refl _))) _

def vals (f : X → Fin b → Int) := row c f q.index

structure Good (q : Heavy X U c d) (f : X → Fin b → Int) (w : U → Fin b → Int) : Prop where
  cut : Partitioned q.cuts q.index q.gaps q.scale.macroWidth q.scale.span
  barrier : 0 < q.scale.barrier
  inner : 0 < q.scale.inner
  pos : 0 < q.scale.names
  left : q.localSheet.Right (c.len q.index) (q.vals f)
  right : q.weights.Right (c.len q.index) (row c w q.index)
  fine : Full d w q.scale.names q.fine
  steps : ∀ z, z < c.len q.index → q.offset z < q.scale.steps
  smooth : ∀ x, Smooth (q.vals f) q.scale.cap q.gaps.short x
  nested : ∀ x, Smooth (q.vals f) q.scale.innerCap q.gaps.near x
  order : ∀ i j, i ≤ j → j < q.targets.size →
    Ordered (q.vals f) q.I (q.targets.get i) (q.targets.get j)

end Heavy
end Diameter.Cuts.Frame
