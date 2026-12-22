module
public import Reach.ByStack

@[expose] public section

/-! Pass one shared address map to the inner loops. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat}
variable {L : Pieces}
open Assembly _root_.Reach.Dyadic

def descend (c : Frame Nat) (L : Pieces) (atCell : Lookup L) (k : Key L) : List Arc :=
  let i := k.1
  let send := fun v => (atCell i k.2,v,false)
  match k.2 with
  | (u,0) => if u < (L.get i).cells.length then [send (target c (L.get i) u)] else []
  | (u,h+1) => [send (atCell i (u,h)),send (atCell i (u+2^h,h))]

def chooseRange (L : Pieces) (atCell : Lookup L) (x : Nat) (i : Fin L.length)
    (p : Bands.Chunk) : List Arc :=
  (walk p.1 p.2.1 (Contours.depth (L.get i)) 0 []).map
    (fun t => (x,atCell i t,p.2.2))

def send (c : Frame Nat) (L : Pieces) (a : Nat) (d : Publish.Layout Nat)
    (atCell : Lookup L) (x : Nat) (i : Fin L.length) :=
  (L.get i).bands x |>.flatMap (fun e =>
    (parts (blocks c L a) d x i e.1 e.2).flatMap (chooseRange L atCell x i))

def install (c : Frame Nat) (a : Nat) (d : Publish.Layout Nat) (r : List Record) :=
  let L := dataList r
  let A := inventory L
  let atCell := index a A
  byCol (send c L a d atCell) (activeRows r) (List.finRange L.length)
    ++ A.flatMap (descend c L atCell)

theorem installed (c a d r) : install c a d r =
    links c r a d ++ internal c (dataList r) a := by
  dsimp only [install]
  rw [inventory_eq,eq_index]
  have eq : send c (dataList r) a d (reserve a (dataList r)) =
      toBlock c (dataList r) a d := by
    funext x i
    have z : chooseRange (dataList r) (reserve a (dataList r)) x i =
        selectedLinks (dataList r) a x i := by
      funext p; simp [chooseRange,walk_eq,selectedLinks]
    simp only [send,toBlock,z]
  rw [eq]
  rfl

def compress (c : Frame Nat) (l : List Arc) (a : Nat) :=
  install c a (layout c (field c l)) (instructions c l)

theorem compress_eq (c l a) : compress c l a = shrink c l a := installed _ _ _ _

theorem certified (g : Drawn c T E) (h : Cert E (graph l) T) (f : ∀ x, T x → x < a) :
    let A := compress c l a
    A.length ≤ budget (total c) ∧ limited T a (total c) A ∧ Cert E (graph A) T := by
  rw [compress_eq]
  exact produce g h f

end Reach.Code
