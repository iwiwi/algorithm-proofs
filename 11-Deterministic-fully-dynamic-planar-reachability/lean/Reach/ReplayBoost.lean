module
public import Reach.ReplaySweep

@[expose] public section

/-! Share one visited table per promoted source while producing the exact supplemental arcs. A replay archive may compact them only after this step. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open Promote Contours

def visits (E : Wave.Arcs) (x : Nat) := search E [(x,true)]

theorem visits_eq (E : Wave.Arcs) (x : Nat) : visits E x = Wave.search E [(x,true)] :=
  search_eq ..

def scan (V : Tree Bool) (x : Nat) := (V.get x).isSome

def lines (B : List Nat) (pos : Nat → Nat) (n : Nat) (D : Tree Nat)
    (x : Nat) (V : Tree Bool) :=
  B.map fun p =>
    (x,p,pattern (fun i => scan V (pos i)) ((List.range n).filter fun i => owns D p (pos i)))

def send (E : Wave.Arcs) (B : List Nat) (pos : Nat → Nat) (n : Nat) (D : Tree Nat) :=
  let L := B.flatMap fun x => lines B pos n D x (visits E x)
  let p := (List.range n).filter fun i => (D.get (pos i)).isSome
  let R := p.map fun i => (pos i,(D.get (pos i)).getD 0,i)
  Hub.block Promote.index Prod.fst Prod.fst L R

theorem send_eq (E : Wave.Arcs) (B : List Nat) (pos : Nat → Nat) (n : Nat) :
    send E B pos n (Promote.first E B) = Promote.send E B pos n := by
  simp only [send,visits_eq]
  rfl

def oneSide (E : Wave.Arcs) (B : List Nat) (c : Frame Nat) :=
  let D := search E (seeds B)
  Hub.plus (send E B (c.port false) (c.len false) D)
    (send E B (c.port true) (c.len true) D)

theorem side_eq (E : Wave.Arcs) (B : List Nat) (c : Frame Nat) :
    oneSide E B c = half E B c := by
  have e : search E (seeds B) = Promote.first E B := search_eq ..
  simp only [oneSide,e,send_eq]; rfl

def pathWire (E : Wave.Arcs) (B : List Nat) : Hub.Wiring :=
  ((square B).filter (fun t => scan (visits E t.1) t.2),B.map (fun y => (y,y)))

theorem pathWire_eq (E : Wave.Arcs) (B : List Nat) :
    pathWire E B = Promote.pathWire E B := by
  simp only [pathWire,visits_eq]; rfl

def supplement (E : Wave.Arcs) (B : List Nat) (c : Frame Nat) :=
  if B.isEmpty then blank else
    Hub.plus (pathWire E B) (Hub.plus (oneSide E B c) (Hub.reverse (oneSide (Sweeps.invert E) B c)))

theorem supplement_eq (E : Wave.Arcs) (B : List Nat) (c : Frame Nat) :
    supplement E B c = Promote.supplement E B c := by
  simp only [supplement,pathWire_eq,side_eq]; rfl

end Reach.Replay
