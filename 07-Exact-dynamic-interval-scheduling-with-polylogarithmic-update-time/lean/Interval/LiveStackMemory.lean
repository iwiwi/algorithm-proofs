module

public import Interval.LiveAllocation

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
open OrderedKeys (Token Tree Slots)
variable {τ : Domain}

namespace RAM

variable {h : Heap τ} {s : Frames τ} {u : Book τ}

abbrev FramesRun (h : Heap τ) (v : Update τ) :=
  Run h (5*v.heap) (fun g => F g v.frames)

abbrev StepRun (h : Heap τ) (v : Transaction τ) :=
  Run h (5*v.heap) (fun g => F g v.core.frames)

def emptyStack (h : Heap τ) : F h [] := ⟨.nil,.nilF⟩

def stack (r : Nat) (p : B h u) (t : F h s) := putF (b:=⟨r,u⟩) p t

def evacuating {h : Heap τ} (t : Tree τ) (s : Frames τ) :
    FramesRun h (evacuate t s) := by
  cases s with
  | nil => exact .pure (emptyStack h)
  | cons b bs =>
    let ⟨_,i,p⟩ := evacuating (h:=h) t bs
    let ⟨_,j,q⟩ := sweeping t b.patch (fromStack p)
    rw [evacuate]
    exact (stack b.rank q (p.up j)).pre (i.add j) (by dsimp only; omega)

def reframing {h : Heap τ} {s : Frames τ} (w : Params) (a : Path)
    (t : Tree τ) (p : F h s) : FramesRun h (reframe w a t s) := by
  cases s with
  | nil => exact .pure p
  | cons b bs =>
    let ⟨p,witness⟩ := unpack p
    let ⟨_,i,tail⟩ := reframing w a t witness
    let ⟨_,j,q⟩ := relaying w none a t (p.up i) (fromStack tail)
    rw [reframe]
    exact (stack b.rank q (tail.up j)).pre (i.add j) (by dsimp only; omega)

def popping {h : Heap τ} {s : Frames τ} (w : Params) (t : Tree τ)
    (i : Job τ.T) (p : F h s) : FramesRun h (pop w t i s) := by
  cases s with
  | nil => exact .pure p
  | cons b bs =>
    let ⟨front,back⟩ := unpack p
    let next : FramesRun h (if b.patch.bag.owns i t then ⟨bs,0,0,0⟩ else pop w t i bs) := by
      split
      · exact .pure back
      · exact popping w t i back
    let ⟨_,a,tail⟩ := next
    let ⟨_,c,q⟩ := revising w none i t (front.up a) (fromStack tail)
    rw [pop]
    exact (stack b.rank q (tail.up c)).pre (a.add c)
      (by simp only [liftDeletion]; omega)

def pushing (w : Params) (t : Tree τ) (r : Nat) (xs : Pool τ.T)
    (p : F h s) : FramesRun h (push w t r xs s) := by
  let ⟨_,i,q⟩ := constructing w none t xs (fromStack p)
  exact (stack r q (p.up i)).pre i (by simp only [push]; omega)

def carrying {h : Heap τ} {s : Frames τ} (w : Params) (t : Tree τ)
    (r : Nat) (xs : Pool τ.T) (p : F h s) : FramesRun h (carry w t r xs s) := by
  cases s with
  | nil => exact pushing w t r xs p
  | cons b bs =>
    rw [carry]
    split
    · exact carrying w t (r+1) (xs ++ b.items) (unpack p).2
    · exact pushing w t r xs p

def completing (w : Params) (t : Tree τ) (slots : Slots τ)
    (xs : Pool τ.T) (v : Update τ) (fixed : Nat) (p : FramesRun h v) :
    StepRun h (finishStage w t slots xs v fixed) := by
  let ⟨_,i,q⟩ := p
  exact (carrying w t 0 xs q).pre i (by simp only [finishStage]; omega)

def staging (w : Params) (u : Core τ) (e : Edit τ.T) (p : F h u.frames) :
    StepRun h (stage w u e) := by
  cases e with
  | put i =>
    let g := u.tree.insert (OrderedKeys.finish i)
    let a := path (OrderedKeys.finish i) u.tree
    exact completing w g.tree _ [i] _ _ (reframing w a g.tree p)
  | del k =>
    rw [stage]
    split
    · exact .pure p
    · rename_i i _
      exact completing w u.tree _ [] _ _ (popping w u.tree i p)

def starting (w : Params) (xs : Pool τ.T) : StepRun [] (beginEpoch w xs) := by
  let ys := (arrange xs).map OrderedKeys.finish
  let t := Tree.median xs.length ys
  let ⟨_,e,q⟩ := constructing w none t xs (P.empty [])
  exact (stack (w.w+1) q (emptyStack _)).pre e (by simp only [beginEpoch,t,ys]; omega)

def resetting (w : Params) (u : Core τ) : StepRun [] (reset w u) :=
  starting w (members u.frames)

def refreshing (u : Core τ) : StepRun [] (refresh u) :=
  evacuating u.tree u.frames

end RAM
end Interval.Live
