module

public import Interval.StepRegion

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

def returnStack (h : Heap τ) (rank : Nat) (a : Rgn τ) (p : Ptr τ) (d : Nat) :
    Instr τ .stack :=
  let m := Phys.save h rank a p
  .ret ⟨m.mem,⟨m.value,d⟩⟩

def op_owns (h : Heap τ) (i : J τ) (t : Tree τ) (p : Ptr τ) :
    Instr τ .flag :=
  match t with
  | .empty => .ret (decide (Phys.count h p ≠ 0))
  | .node _ x l r =>
    if leftOf x i then .go (.owns h i l (RAM.load h p).a)
    else .go (.owns h i r (RAM.load h p).b)

def op_collect (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Instr τ .jobs :=
  match n with
  | 0 => .ret []
  | n+1 =>
    match Phys.peekF h p with
    | none => .ret []
    | some b => .push (.enumerate h (h.length+1) b.patch.bag) (.collected h n b.next)

def op_reframe (w : Params) (path : Path) (t : Tree τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Instr τ .stack :=
  match n with
  | 0 => .ret ⟨h,⟨.nil,1⟩⟩
  | n+1 =>
    match Phys.peekF h p with
    | none => .ret ⟨h,⟨.nil,1⟩⟩
    | some b => .push (.reframe w path t h n b.next) (.reframed w path t b.rank b.patch)

def op_evacuate (t : Tree τ) (g : Heap τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Instr τ .stack :=
  match n with
  | 0 => .ret ⟨h,⟨.nil,1⟩⟩
  | n+1 =>
    match Phys.peekF g p with
    | none => .ret ⟨h,⟨.nil,1⟩⟩
    | some b => .push (.evacuate t g h n b.next) (.evacuated g t b.rank b.patch)

def op_pop (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) :
    Instr τ .stack :=
  match n with
  | 0 => .ret ⟨h,⟨.nil,1⟩⟩
  | n+1 =>
    match Phys.peekF h p with
    | none => .ret ⟨h,⟨.nil,1⟩⟩
    | some b => .push (.owns h i t b.patch.bag) (.found w t i h n b.next b.rank b.patch)

def op_push (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (p : Ptr τ) :
    Instr τ .stack :=
  .push (.construct w none t h xs (Phys.current h p)) (.saved r p 0)

def op_carry (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) :
    Instr τ .stack :=
  match n with
  | 0 => .go (.push w t h r xs p)
  | n+1 =>
    match Phys.peekF h p with
    | none => .go (.push w t h r xs p)
    | some b =>
      if b.rank = r then
        .push (.enumerate h (h.length+1) b.patch.bag) (.carryJobs w t h r xs n b.next)
      else .go (.push w t h r xs p)

def k_collected (h : Heap τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Instr τ .jobs :=
  .push (.collect h n p) (.listedR out)

def k_reframed (w : Params) (path : Path) (t : Tree τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Instr τ .stack :=
  .push (.move w none path t out.mem old (Phys.current out.mem out.value.out))
    (.saved rank out.value.out out.value.heap)

def k_saved (rank : Nat) (p : Ptr τ) (d : Nat) (out : Payload τ .region) :
    Instr τ .stack :=
  returnStack out.mem rank out.value.out p (1+out.value.heap+d)

def k_evacuated (g : Heap τ) (t : Tree τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Instr τ .stack :=
  .push (.sweep g t out.mem old (Phys.current out.mem out.value.out))
    (.saved rank out.value.out out.value.heap)

def k_found (w : Params) (t : Tree τ) (i : J τ) (h : Heap τ) (n : Nat) (p : Ptr τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .flag) :
    Instr τ .stack :=
  if out then
    .push (.revise w none i t h old (Phys.current h p)) (.updated rank p 0)
  else .push (.pop w t i h n p) (.popped w t i rank old)

def k_popped (w : Params) (t : Tree τ) (i : J τ) (rank : Nat) (old : Rgn τ) (out : Payload τ .stack) :
    Instr τ .stack :=
  .push (.revise w none i t out.mem old (Phys.current out.mem out.value.out))
    (.updated rank out.value.out out.value.heap)

def k_updated (rank : Nat) (p : Ptr τ) (d : Nat) (out : Payload τ .revision) :
    Instr τ .stack :=
  returnStack out.mem rank out.value.out.1 p (1+out.value.heap+d)

def k_carryJobs (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (xs : Jobs τ) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Instr τ .stack :=
  .push (.append xs out) (.carryNext w t h (r+1) n p)

def k_carryNext (w : Params) (t : Tree τ) (h : Heap τ) (r : Nat) (n : Nat) (p : Ptr τ) (out : Payload τ .jobs) :
    Instr τ .stack :=
  .go (.carry w t h r out n p)

end Engine
end Interval.Live
