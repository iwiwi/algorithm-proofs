module

public import Interval.StepPorts

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

inductive Req (τ : Domain) : Port → Type where
  -- AVL and assembly
  | first (h : Heap τ) (n : Nat) (p : Ptr τ) (a : Nat) : Req τ .first
  | border (h : Heap τ) (right : Bool) (n : Nat) (p : Ptr τ) : Req τ .border
  | meld (h : Heap τ) (k : Point τ) (n : Nat) (p : Ptr τ) (q : Ptr τ) : Req τ .rope
  | clip (h : Heap τ) (right : Bool) (k : Point τ) (n : Nat) (p : Ptr τ) : Req τ .rope
  | merge (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) : Req τ .rope
  | dye (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) : Req τ .rope
  | spread (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (v : Value τ) : Req τ .rope
  | mask (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) : Req τ .rope
  | fuse (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) : Req τ .panel
  | slice (h : Heap τ) (right : Bool) (k : Point τ) (s : Sources τ) : Req τ .source
  | assemble (h : Heap τ) (m : Plan τ) (s : Sources τ) : Req τ .panel
  -- Searches
  | point (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) : Req τ .tag
  | inverse (h : Heap τ) (k : Nat) (z : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) : Req τ .key
  | suffix (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) : Req τ .tag
  | prefixPart (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) (a : Tag τ) : Req τ .tag
  | span (h : Heap τ) (x : Point τ) (y : Point τ) (n : Nat) (p : Ptr τ) : Req τ .tag
  | locate (h : Heap τ) (x : Point τ) (n : Nat) (p : Ptr τ) : Req τ .maybe
  | earlier (h : Heap τ) (y : Point τ) (n : Nat) (p : Ptr τ) (a : Point τ) : Req τ .key
  | tall (h : Heap τ) (p : Ptr τ) (q : Ptr τ) : Req τ .flag
  | observe (h : Heap τ) (t : Ptr τ) (s : Ptr τ) (x : Point τ) : Req τ .value
  | seek (h : Heap τ) (u : Window τ) (k : Nat) (z : Point τ) : Req τ .key
  | ask (h : Heap τ) (u : Window τ) (a : Point τ) (b : Point τ) (i : Value τ) (j : Value τ) : Req τ .maybe
  | probe (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) : Req τ .maybe
  | both (h : Heap τ) (u : Window τ) (v : Window τ) (c : Nat) (k : Nat) (z : Point τ) : Req τ .key
  | joinTest (h : Heap τ) (u : Window τ) (v : Window τ) (a : Point τ) (b : Point τ) : Req τ .choice
  | changeTest (h : Heap τ) (u : Window τ) (v : Window τ) (old : Ptr τ) (y : Point τ) (a : Point τ) (b : Point τ) : Req τ .choice
  -- Batching
  | emit (h : Heap τ) (test : Test τ) (n : Nat) (a : Point τ) (b : Point τ) (rest : Commands τ) : Req τ .batch
  | send (h : Heap τ) (a : Point τ) (n : Nat) (p : Ptr τ) (rest : Commands τ) : Req τ .batch
  | plan (d : Nat) (n : Nat) (xs : Commands τ) : Req τ .median
  | compile (h : Heap τ) (s : Sources τ) (copy : Bool) (xs : Batch τ) : Req τ .table
  | repair (h : Heap τ) (w : Params) (x : Point τ) (s : Sources τ) (test : Test τ) (yes : Bool) : Req τ .table
  | copy (g : Heap τ) (h : Heap τ) (m : Two τ) (base : Ptr τ) : Req τ .table
  -- Spatial regions
  | append (xs : Jobs τ) (ys : Jobs τ) : Req τ .jobs
  | enumerate (h : Heap τ) (n : Nat) (p : Ptr τ) : Req τ .jobs
  | partition (x : Token τ) (xs : Jobs τ) : Req τ .halves
  | construct (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (xs : Jobs τ) (s : Base τ) : Req τ .region
  | rejoin (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) : Req τ .revision
  | revise (w : Params) (z : Fence τ) (i : J τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) : Req τ .revision
  | move (w : Params) (z : Fence τ) (path : Path) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) : Req τ .region
  | sweep (g : Heap τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) : Req τ .region
  -- Frames
  | owns (h : Heap τ) (i : J τ) (t : Tree τ) (p : Ptr τ) : Req τ .flag
  | collect (h : Heap τ) (n : Nat) (p : Ptr τ) : Req τ .jobs
  | reframe (w : Params) (path : Path) (t : Tree τ) (h : Heap τ) (n : Nat) (p : Ptr τ) : Req τ .stack
  | evacuate (t : Tree τ) (g : Heap τ) (h : Heap τ) (n : Nat) (p : Ptr τ) : Req τ .stack
  | pop (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) : Req τ .stack
  | push (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (p : Ptr τ) : Req τ .stack
  | carry (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) : Req τ .stack
  -- Spatial tree and handle dictionary
  | lookup (s : Slots τ) (d : Nat) (k : Nat) : Req τ .item
  | assign (s : Slots τ) (v : Option (J τ)) (d : Nat) (k : Nat) : Req τ .slots
  | tabulate (w : Params) (xs : Jobs τ) : Req τ .slots
  | bisect (d : Nat) (xs : Jobs τ) : Req τ .halves
  | weave (xs : Jobs τ) (ys : Jobs τ) : Req τ .jobs
  | sort (d : Nat) (xs : Jobs τ) : Req τ .jobs
  | map (xs : Jobs τ) : Req τ .tokens
  | split (d : Nat) (xs : Toks τ) : Req τ .split
  | select (d : Nat) (xs : Toks τ) : Req τ .tree
  | flatten (t : Tree τ) : Req τ .tokens
  | concat (xs : Toks τ) (ys : Toks τ) : Req τ .tokens
  | inject (x : Token τ) (xs : Toks τ) : Req τ .tokens
  | replace (t : Tree τ) (x : Token τ) : Req τ .tree
  | insert (x : Token τ) (t : Tree τ) : Req τ .moved
  | retire (t : Tree τ) (path : Path) : Req τ .number
  | setup (w : Params) (xs : Jobs τ) : Req τ .setup
  | route (w : Params) (t : Tree τ) (s : Slots τ) (i : J τ) : Req τ .routed
  -- Transactions
  | stage (w : Params) (h : Heap τ) (s : Ctl τ) (e : Edit τ.T) : Req τ .operation
  | build (w : Params) (xs : Jobs τ) : Req τ .operation
  | reset (w : Params) (g : Heap τ) (u : Ctl τ) : Req τ .operation
  | refresh (g : Heap τ) (u : Ctl τ) : Req τ .operation
  | width (n : Nat) (d : Nat) : Req τ .depth
  | read (h : Heap τ) (p : Ptr τ) : Req τ .number
  | init (w : Params) (xs : Jobs τ) : Req τ .finished
  | edit (w : Params) (s : Phys.State τ) (e : Edit τ.T) : Req τ .finished
  | query (s : Phys.State τ) : Req τ .number

def Req.buffers {k : Port} : Req τ k → Nat
  | .first _ _ _ _ => 0
  | .border _ _ _ _ => 0
  | .meld _ _ _ _ _ => 0
  | .clip _ _ _ _ _ => 0
  | .merge _ _ _ _ => 0
  | .dye _ _ _ _ => 0
  | .spread _ _ _ _ _ => 0
  | .mask _ _ _ _ => 0
  | .fuse _ _ _ _ => 0
  | .slice _ _ _ _ => 0
  | .assemble _ m _ => planCells m
  | .point _ _ _ _ => 0
  | .inverse _ _ _ _ _ _ => 0
  | .suffix _ _ _ _ _ => 0
  | .prefixPart _ _ _ _ _ => 0
  | .span _ _ _ _ _ => 0
  | .locate _ _ _ _ => 0
  | .earlier _ _ _ _ _ => 0
  | .tall _ _ _ => 0
  | .observe _ _ _ _ => 0
  | .seek _ _ _ _ => 0
  | .ask _ _ _ _ _ _ => 0
  | .probe _ _ _ _ _ => 0
  | .both _ _ _ _ _ _ => 0
  | .joinTest _ _ _ _ _ => 0
  | .changeTest _ _ _ _ _ _ _ => 0
  | .emit _ _ _ _ _ rest => rest.length
  | .send _ _ _ _ rest => rest.length
  | .plan _ _ xs => xs.length
  | .compile _ _ _ xs => xs.actions.length
  | .repair _ _ _ _ _ _ => 0
  | .copy _ _ _ _ => 0
  | .append xs ys => xs.length+ys.length
  | .enumerate _ _ _ => 0
  | .partition _ xs => xs.length
  | .construct _ _ _ _ xs _ => xs.length
  | .rejoin _ _ _ _ _ _ _ _ _ _ => 0
  | .revise _ _ _ _ _ _ _ => 0
  | .move _ _ _ _ _ _ _ => 0
  | .sweep _ _ _ _ _ => 0
  | .owns _ _ _ _ => 0
  | .collect _ _ _ => 0
  | .reframe _ _ _ _ _ _ => 0
  | .evacuate _ _ _ _ _ => 0
  | .pop _ _ _ _ _ _ => 0
  | .push _ _ _ _ xs _ => xs.length
  | .carry _ _ _ _ xs _ _ => xs.length
  | .lookup _ _ _ => 0
  | .assign _ _ _ _ => 0
  | .tabulate _ xs => xs.length
  | .bisect _ xs => xs.length
  | .weave xs ys => xs.length+ys.length
  | .sort _ xs => xs.length
  | .map xs => xs.length
  | .split _ xs => xs.length
  | .select _ xs => xs.length
  | .flatten _ => 0
  | .concat xs ys => xs.length+ys.length
  | .inject _ xs => xs.length
  | .replace _ _ => 0
  | .insert _ _ => 0
  | .retire _ _ => 0
  | .setup _ xs => xs.length
  | .route _ _ _ _ => 0
  | .stage _ _ _ _ => 0
  | .build _ xs => xs.length
  | .reset _ _ _ => 0
  | .refresh _ _ => 0
  | .width _ _ => 0
  | .read _ _ => 0
  | .init _ xs => xs.length
  | .edit _ _ _ => 0
  | .query _ => 0

attribute [local simp] Req.buffers

end Engine
end Interval.Live
