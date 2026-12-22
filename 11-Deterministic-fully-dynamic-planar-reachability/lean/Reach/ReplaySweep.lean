module
public import Reach.ReplaySample

@[expose] public section

/-! Evaluate each diagonal level once and share the four doubled searches across the incidences of a frame. The lists agree in order, including repetitions, before any change of hub representation. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open Contours Sweeps
abbrev Rounds := List Sweeps.Task × List Bundle

def sweep (n : Nat) (pos : Nat → Nat) (t : Sweeps.Task) : Nat → Rounds
  | 0 => ([t],[])
  | k+1 =>
    let r := sweep n pos t k
    (advance n pos r.1,r.2 ++ prints n pos r.1)

theorem sweep_eq (n : Nat) (pos : Nat → Nat) (t : Sweeps.Task) (k : Nat) :
    sweep n pos t k = (tasks n pos [t] k,paper n pos t k) := by
  induction k with
  | zero => simp [sweep,paper,tasks]
  | succ k ih =>
    rw [sweep,ih,tasks,show paper n pos t (k+1) = paper n pos t k ++ page n pos t k by
      simp [paper,List.range_succ]]
    rfl

def diagonal (n : Nat) (p : Nat → Nat) (l : List Arc) :=
  wires n p (sweep n p (l,List.range n) (Bracket.depth n)).2

def ordinary (c : Frame Nat) (l : List Arc) :=
  let diag u := diagonal (c.len u) (c.port u) l
  Hub.plus (Hub.plus (diag false) (between c l true)) (Hub.plus (between c l false) (diag true))

theorem ordinary_eq (c : Frame Nat) (l : List Arc) : ordinary c l = plainW c l := by
  simp only [ordinary,diagonal,sweep_eq]; rfl

abbrev Ends := Brush.Stack Nat × Brush.Stack Nat
abbrev Spans := Ends × Ends
abbrev Field := Spans × Spans

def measure (g : List Arc) (A : Wave.Arcs) (n : Nat) : Ends :=
  (Brush.backward g A, Brush.backward g (Brush.down n A))

def lanes (g : List Arc) (pos : Nat → Nat) (n : Nat) : Spans :=
  (measure g (Code.keyList pos n false) n,measure g (Code.keyList pos n true) n)

def ranges (c : Frame Nat) (l : List Arc) : Field :=
  let g := Code.doubled l
  (lanes g (c.port false) (c.len false),lanes g (c.port true) (c.len true))

def pick (D : Ends) (n x : Nat) :=
  Brush.combine n (D.1.owner (Code.key (x,false))) (D.2.owner (Code.key (x,false)))

def region (c : Frame Nat) (F : Field) (z : Nat × Nat) : Rect :=
  (z.1,z.2, (pick F.1.1 (c.len false) z.1,pick F.1.2 (c.len false) z.1),
    pick F.2.1 (c.len true) z.1,pick F.2.2 (c.len true) z.1)

theorem region_eq (c : Frame Nat) (l : List Arc) : region c (ranges c l) = rect c l := by
  funext z; rfl

def paint (c : Frame Nat) (l : List Arc) : Mesh :=
  let W := ordinary c l
  let F := ranges c l
  let p := W.1.map (region c F)
  let q := W.2.map (pin c)
  (Hub.block (bitIndex false) Prod.fst Prod.fst p q,Hub.block (bitIndex true) Prod.fst Prod.fst p q)

theorem paint_eq (c : Frame Nat) (l : List Arc) : paint c l = mesh c l := by
  simp only [paint,ordinary_eq,region_eq]; rfl

end Reach.Replay
