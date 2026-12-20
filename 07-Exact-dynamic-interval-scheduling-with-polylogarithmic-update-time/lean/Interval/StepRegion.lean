module

public import Interval.StepBatch

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

def top (h : Heap τ) (l r : Rgn τ) : Req τ .flag :=
  .tall h l.main.starts r.main.starts

def returnParent (h : Heap τ) (x : Token τ) (m : Two τ) (l r : Rgn τ) (n : Nat) :
    Instr τ .region :=
  let y := Phys.parent h x m l r
  .ret ⟨y.mem,⟨y.value,n⟩⟩

def op_append (xs : Jobs τ) (ys : Jobs τ) :
    Instr τ .jobs :=
  match xs with
  | [] => .ret ys
  | i::is => .push (.append is ys) (.cons i)

def op_enumerate (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Instr τ .jobs :=
  match n with
  | 0 => .ret []
  | n+1 =>
    match Phys.cargo h p with
    | .empty => .ret []
    | .one i => .ret [i]
    | .node m l r =>
      if m = 0 then .ret []
      else .push (.enumerate h n l) (.listedL h n r)

def op_partition (x : Token τ) (xs : Jobs τ) :
    Instr τ .halves :=
  match xs with
  | [] => .ret ([],[])
  | i::is => .push (.partition x is) (.partition i (leftOf x i))

def op_construct (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (xs : Jobs τ) (s : Base τ) :
    Instr τ .region :=
  match xs with
  | [] => .ret ⟨h,⟨.borrow s,1⟩⟩
  | i::is =>
    match t with
    | .empty => .ret ⟨h,⟨.single i,1⟩⟩
    | .node _ x l r => .push (.partition x (i::is)) (.divide w z x l r h s)

def op_rejoin (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) :
    Instr τ .revision :=
  .push (top h l r) (.newHeight w z x h (old.view h).table (s.page h) l r y size)

def op_revise (w : Params) (z : Fence τ) (i : J τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Instr τ .revision :=
  match t with
  | .empty => .ret ⟨h,⟨(.borrow (.empty _),.center i.r),1⟩⟩
  | .node _ x l r =>
    if leftOf x i then
      .push (.revise w z i l h (u.left h) (s.left h)) (.editL h w z x u s (u.right h))
    else
      .push (.revise w (some x) i r h (u.right h) (s.right h)) (.editR w z x u s (u.left h))

def op_move (w : Params) (z : Fence τ) (path : Path) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Instr τ .region :=
  match path,t with
  | [],_ => .push (.enumerate h (h.length+1) u.bag) (.rebuild w z t h s)
  | true::a,.node _ x l _ =>
    .push (.move w z a l h (u.left h) (s.left h)) (.moveL x (u.view h).table (u.right h))
  | false::a,.node _ x _ r =>
    .push (.move w (some x) a r h (u.right h) (s.right h)) (.moveR x (u.view h).table (u.left h))
  | _::_,.empty => .ret ⟨h,⟨u,1⟩⟩

def op_sweep (g : Heap τ) (t : Tree τ) (h : Heap τ) (u : Rgn τ) (s : Base τ) :
    Instr τ .region :=
  match t with
  | .empty =>
    match Phys.cargo g u.bag with
    | .one i => .ret ⟨h,⟨.single i,1⟩⟩
    | _ => .ret ⟨h,⟨.borrow s,1⟩⟩
  | .node _ x l r =>
    if Phys.count g u.bag = 0 then .ret ⟨h,⟨.borrow s,1⟩⟩
    else .push (.sweep g l h (u.left g) (s.left h))
      (.sweepL g x r (u.view g).table (u.right g) (s.page h) (s.right h))

def k_cons (i : J τ) (out : Payload τ .jobs) :
    Instr τ .jobs :=
  .ret (i::out)

def k_listedL (h : Heap τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Instr τ .jobs :=
  .push (.enumerate h n p) (.listedR out)

def k_listedR (xs : Jobs τ) (out : Payload τ .jobs) :
    Instr τ .jobs :=
  .go (.append xs out)

def k_partition (i : J τ) (left : Bool) (out : Payload τ .halves) :
    Instr τ .halves :=
  if left then .ret (i::out.1,out.2) else .ret (out.1,i::out.2)

def k_divide (w : Params) (z : Fence τ) (x : Token τ) (l : Tree τ) (r : Tree τ) (h : Heap τ) (s : Base τ) (out : Payload τ .halves) :
    Instr τ .region :=
  .push (.construct w z l h out.1 (s.left h))
    (.madeL w z x r out.2 (s.page h) (s.right h))

def k_madeL (w : Params) (z : Fence τ) (x : Token τ) (r : Tree τ) (ys : Jobs τ) (base : Ptr τ) (s : Base τ) (out : Payload τ .region) :
    Instr τ .region :=
  .push (.construct w (some x) r out.mem ys s)
    (.madeR w z x out.value.out base out.value.heap)

def k_madeR (w : Params) (z : Fence τ) (x : Token τ) (l : Rgn τ) (base : Ptr τ) (d : Nat) (out : Payload τ .region) :
    Instr τ .region :=
  .push (top out.mem l out.value.out)
    (.height w z x out.mem l out.value.out base (1+d+out.value.heap))

def k_height (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (l : Rgn τ) (r : Rgn τ) (base : Ptr τ) (d : Nat) (out : Payload τ .flag) :
    Instr τ .region :=
  let test : Test τ := ⟨l.view h,r.view h,none⟩
  .push (.repair h w (bound z) (Phys.initial base) test out) (.makeNode x l r d)

def k_makeNode (x : Token τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) (out : Payload τ .table) :
    Instr τ .region :=
  returnParent out.mem x out.value.out l r (d+out.value.heap)

def k_newHeight (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (a : Two τ) (base : Ptr τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) (out : Payload τ .flag) :
    Instr τ .revision :=
  let test : Test τ := ⟨l.view h,r.view h,some (a.full,y)⟩
  .push (.repair h w (bound z) ⟨a,base⟩ test out) (.repaired x l r y size)

def k_repaired (x : Token τ) (l : Rgn τ) (r : Rgn τ) (y : Point τ) (size : Nat) (out : Payload τ .table) :
    Instr τ .revision :=
  let node := Phys.parent out.mem x out.value.out l r
  .ret ⟨node.mem,⟨(node.value,y),1+size+out.value.heap⟩⟩

def k_editL (h : Heap τ) (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (right : Rgn τ) (out : Payload τ .revision) :
    Instr τ .revision :=
  .push (view h (right.view h) out.value.out.2)
    (.editPoint w z x out.mem old s out.value.out.1 right out.value.heap)

def k_editPoint (w : Params) (z : Fence τ) (x : Token τ) (h : Heap τ) (old : Rgn τ) (s : Base τ) (l : Rgn τ) (r : Rgn τ) (d : Nat) (out : Payload τ .value) :
    Instr τ .revision :=
  .go (.rejoin w z x h old s l r out.last d)

def k_editR (w : Params) (z : Fence τ) (x : Token τ) (old : Rgn τ) (s : Base τ) (left : Rgn τ) (out : Payload τ .revision) :
    Instr τ .revision :=
  .go (.rejoin w z x out.mem old s left out.value.out.1 out.value.out.2 out.value.heap)

def k_rebuild (w : Params) (z : Fence τ) (t : Tree τ) (h : Heap τ) (s : Base τ) (out : Payload τ .jobs) :
    Instr τ .region :=
  .go (.construct w z t h out s)

def k_moveL (x : Token τ) (old : Two τ) (right : Rgn τ) (out : Payload τ .region) :
    Instr τ .region :=
  returnParent out.mem x old out.value.out right (1+out.value.heap)

def k_moveR (x : Token τ) (old : Two τ) (left : Rgn τ) (out : Payload τ .region) :
    Instr τ .region :=
  returnParent out.mem x old left out.value.out (1+out.value.heap)

def k_sweepL (g : Heap τ) (x : Token τ) (r : Tree τ) (old : Two τ) (rest : Rgn τ) (base : Ptr τ) (s : Base τ) (out : Payload τ .region) :
    Instr τ .region :=
  .push (.sweep g r out.mem rest s)
    (.sweepR g x old base out.value.out out.value.heap)

def k_sweepR (g : Heap τ) (x : Token τ) (old : Two τ) (base : Ptr τ) (left : Rgn τ) (d : Nat) (out : Payload τ .region) :
    Instr τ .region :=
  .push (.copy g out.mem old base)
    (.makeNode x left out.value.out (1+d+out.value.heap))

end Engine
end Interval.Live
