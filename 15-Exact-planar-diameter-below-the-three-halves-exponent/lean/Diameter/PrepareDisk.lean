module

public import Diameter.ExplicitRows

@[expose] public section

/-!
# The disk index from its two lists of weight names

Distance entries for targets come entirely from the opened map. The only
additional vertex data are the choice of targets and their scalar offsets.
-/

namespace Diameter.Opening.Panel

open Planar.QCircuit Names Cuts.Frame

variable {X Y F U V : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f m k j N A : Nat} {r : Gallery u face n} {p : u.p.F} {o : Origin G}
  {ht : X → Nat}

variable (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
  (l : Panel r o p k) {c : Cuts l.sites.b m} {d : Cuts l.sites.b j}
  (g : Cuts.Frame c d) (I : Index V N) (y : V → r.V p) (bonus : Reward V)
  (want : U → Nat) (a : Sizes) (coarse : Sheets U m) (fine : Sheets U j)

def assemble : Meter (Scene V U c d N l.rim.m) :=
  let q := l.materialize I y (Nat.lt_of_lt_of_le c.pos c.size) a
  let roots := q.out.2
  let u := l.localNames I c roots
  let v := l.localNames I d roots
  let t := Cuts.prepare I d v.out fine
  ⟨⟨⟨g,roots,t.out,fine,bonus,want,a.H,k⟩,I,l.place,a.scale,a.D,u.out,coarse⟩,
    q.work+u.work+v.work+t.work+12⟩

def nameCost (N m s W : Nat) := totalFee N m s (cmpRate l.sites.b k) (5+k) (types s W) k

def arrangeCost (m j N : Nat) (a : Sizes) :=
  l.materialCost N a +
    l.nameCost N m a.T a.W + l.nameCost N j a.micro a.W +
    Cuts.deckCost N j a.L a.L a.micro + 12

structure Supported (l : Panel r o p k) (a : Sizes) (y : V → r.V p) (bonus : Reward V)
    (w : U → Fin l.sites.b → Int) (ht : X → Nat) : Prop where
  grade : Graded o a.W ht
  faithful : o.Exact
  connected : Reaches o.original
  bound : ∀ d, o.w d ≤ (a.P : Int)
  price : l.sectionAt.vertices.n*a.P ≤ a.H
  weights : Small w a.H
  offset : bonus.Bounds a.H
  real : ∀ x, r.genuine o (y x)

variable {y bonus a coarse fine} {w : U → Fin l.sites.b → Int}
  (support : l.Supported a y bonus w ht)
  (valid : a.Valid k m N A) (big : Cuts.Aligned l.place a.T c)
  (small : Cuts.Aligned l.place a.micro d)
  (right : Full c w a.R coarse) (tiny : Full d w a.L fine)
  (room : 16*(n+h+f+1) < 2^k)

include S support valid big small right tiny room

theorem assembled :
    let z := l.assemble g I y bonus want a coarse fine
    z.work ≤ l.arrangeCost m j N a ∧
      ∃ B v, z.out.Legal B v (l.rows y) w a.L a.R a.Y a.micro := by
  have := dart_bound u S.darts
  have := l.rim.bound
  have := l.sites.bound
  obtain ⟨st,price⟩ := l.materialize_spec I y S support.grade support.bound support.connected
    (Nat.lt_of_lt_of_le c.pos c.size) room support.real valid.rows
  obtain ⟨u,cu⟩ := l.localPrice S support.grade support.faithful big valid.width I valid.rows st
  obtain ⟨v,cv⟩ := l.localPrice S support.grade support.faithful small valid.micro I valid.rows st
  obtain ⟨t,ct⟩ := Cuts.prepare_spec I v tiny (Cuts.width small valid.micro)
  have names : a.R ≤ 2^k := Nat.le_trans (Nat.le_mul_of_pos_right a.R c.pos) valid.names
  refine ⟨Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add price cu) cv) ct) _,
    _,_,⟨st,v,tiny,t,l.angular S y,l.prices y support.bound support.price,
    support.weights,support.offset,valid.room⟩,u,right,l.limitsRise S support.grade support.faithful big valid.width y,
    big,small,valid.steps,rfl,valid.micro,
    valid.span,valid.barrier,rfl,valid.inner,l.increments S support.grade support.faithful big valid.width y,
    l.innerIncrements S support.grade support.faithful big valid.width y,types_pos ..,
    valid.rows,names,valid.bands,?_,?_,?_,?_,?_⟩
  all_goals change _ ≤ a.Y
  · unfold Sizes.Y;omega
  · change a.L ≤ _
    unfold Sizes.Y;omega
  · change a.T ≤ _
    unfold Sizes.Y;omega
  · change a.scale.bands ≤ _
    unfold Sizes.Y;omega
  · change a.scale.options ≤ _
    unfold Sizes.Y;omega

end Diameter.Opening.Panel
