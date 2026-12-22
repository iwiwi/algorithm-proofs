module
public import Reach.ReplayEdit

@[expose] public section

/-! Concrete phase data for the evaluator. It may stop the hierarchy at the first single root. The correctness argument below accepts every finite height. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open Process Poll
variable {g : Source} {A : Arcs} {u : Cmd} {L : List Cmd} {R a b h n : Nat}
  {Z : Rails.Overlay} {x y : Nat}

structure Scene where
  n : Nat
  A : Arcs
  E : Arcs
  S : Foil.Sheet
  T : Foil.Tags
  h : Nat
  D : Book

def limit (n : Nat) (S : Foil.Sheet) (T : Foil.Tags) :=
  ((List.range (Poll.height n)).find? (fun i => decide ((Rails.ids S T i).length ≤ 1))).getD
    (Poll.height n)

def startScene (n : Nat) (A : Arcs) : Scene :=
  let E := links n A
  let S := sheet n E
  let T := marks S (period n)
  let h := limit n S T
  ⟨n,A,E,S,T,h,book S T (h+1)⟩

def top (g : Source) :=
  limit g.n (Apex.rows g) (Apex.marks g (period g.n))

def layout (g : Source) : Scene :=
  let T := Apex.marks g (period g.n)
  ⟨g.n,g.raw,Apex.augmented g,Apex.rows g,T,top g,book (Apex.rows g) T (top g+1)⟩

theorem start_eq (g : Source) : startScene g.n g.raw = layout g := by
  simp only [startScene,sheet_eq,marks_eq]
  rw [links_eq]; rfl

def Scene.port (c : Scene) (x : Nat) := DF.addr (x,((group c.E).bucket x).headD 0)
def Scene.node (c : Scene) (x : Nat) := Rails.center (c.port x)
def Scene.pairOf (c : Scene) (u : Cmd) := [c.port u.2.1,c.port u.2.2]
def Scene.pins (c : Scene) (L : List Cmd) := L.flatMap c.pairOf
def Scene.extra (c : Scene) (L : List Cmd) :=
  (Poll.extra L).map (fun e => (c.node e.1,c.node e.2))

def Scene.mask (c : Scene) (L : List Cmd) (w : Nat) :=
  !Brush.marks (Poll.stamp c.E) w || (Brush.marks (Poll.stamp c.A) w && !Brush.marks (banned L) w)

def Scene.impact (c : Scene) (u : Cmd) :=
  c.pairOf u ++ if Brush.marks (Poll.stamp c.E) (key u.2) then [DF.addr u.2] else []

def Scene.initial (c : Scene) :=
  origin c.S c.T (c.mask []) (c.h+1) c.D

def Scene.patch (c : Scene) (Z : Rails.Overlay) (L : List Cmd) (u : Cmd) :=
  edit c.S c.T (c.mask (u::L)) (c.pins (u::L)) (c.impact u)
    (period c.n) (eighth c.n) (c.h+1) c.D Z

def Scene.network (c : Scene) (Z : Rails.Overlay) (L : List Cmd) :=
  Rails.exposedGraph .tip Z (c.mask L) c.S c.T (period c.n) (eighth c.n) c.h (c.pins L)
    ++ c.extra L

def Scene.query (c : Scene) (Z : Rails.Overlay) (L : List Cmd) (u : Cmd) :=
  scan (visits (c.network (c.patch Z L u) (u::L)) (c.node u.2.1)) (c.node u.2.2)

def Holds (g : Source) (L : List Cmd) (Z : Rails.Overlay) :=
  Consistent (Apex.rows g) (Apex.marks g (period g.n)) (mask g L) (pins g L)
    (period g.n) (eighth g.n) (top g+1) Z

theorem began (g : Source) : Holds g [] (layout g).initial :=
  origin_ok (ready g (period_pos _)) _ _ _ _

theorem Holds.step (q : Holds g L Z) (t : Valid g (u::L)) :
    Holds g (u::L) ((layout g).patch Z L u) :=
  Consistent.advance q (ready g (period_pos _)) (changed (period_pos _) t)

end Reach.Replay
