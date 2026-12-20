module

public import Interval.StepTrip

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

def stamp (a : Op τ (Ptr τ)) (n : Nat) : Stamped τ (Ptr τ) := ⟨a.mem,a.value,n⟩

def join (h : Heap τ) (k : Point τ) (p q : Ptr τ) : Req τ .rope :=
  .meld h k (Phys.ht h p + Phys.ht h q + 1) p q

def op_first (h : Heap τ) (n : Nat) (p : Ptr τ) (a : Nat) :
    Instr τ .first :=
  match n with
  | 0 => .ret (Phys.edge h p,a+1)
  | n+1 =>
    match Phys.peek h p with
    | .run v => .ret (v,a+1)
    | .node _ _ _ _ l _ => .go (.first h n l (a+1))

def op_border (h : Heap τ) (right : Bool) (n : Nat) (p : Ptr τ) :
    Instr τ .border :=
  match n with
  | 0 => .ret (none,1)
  | n+1 =>
    match Phys.peek h p with
    | .run _ => .ret (none,1)
    | .node _ _ _ k l r => .push (.border h right n (if right then r else l)) (.boundary k)

def op_meld (h : Heap τ) (k : Point τ) (n : Nat) (p : Ptr τ) (q : Ptr τ) :
    Instr τ .rope :=
  match n with
  | 0 => .ret (stamp (Phys.fork h k p q) 1)
  | n+1 =>
    if Phys.ht h q+1 < Phys.ht h p then
      match Phys.peek h p with
      | .node _ _ _ x u v => .push (.meld h k n v q) (.balanceL x u)
      | _ => .ret (stamp (Phys.fork h k p q) 1)
    else if Phys.ht h p+1 < Phys.ht h q then
      match Phys.peek h q with
      | .node _ _ _ x u v => .push (.meld h k n p u) (.balanceR x v)
      | _ => .ret (stamp (Phys.fork h k p q) 1)
    else .ret (stamp (Phys.fork h k p q) 1)

def op_clip (h : Heap τ) (right : Bool) (k : Point τ) (n : Nat) (p : Ptr τ) :
    Instr τ .rope :=
  match n with
  | 0 => .ret ⟨h,p,1⟩
  | n+1 =>
    match Phys.peek h p with
    | .run _ => .ret ⟨h,p,1⟩
    | .node _ _ _ x l r =>
      if right then
        if x.lt k then .push (.clip h true k n r) (.increase 1)
        else if k.lt x then .push (.clip h true k n l) (.clipJoin true x r)
        else .ret ⟨h,r,1⟩
      else
        if k.lt x then .push (.clip h false k n l) (.increase 1)
        else if x.lt k then .push (.clip h false k n r) (.clipJoin false x l)
        else .ret ⟨h,l,1⟩

def op_merge (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) :
    Instr τ .rope :=
  .push (.first h h.length q 0) (.seam h k p q)

def op_dye (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) :
    Instr τ .rope :=
  .push (.border h (!right) h.length p.full) (.fill h right p v)

def op_spread (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (v : Value τ) :
    Instr τ .rope :=
  .push (.dye h false p v) (.coat k q v)

def op_mask (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) :
    Instr τ .rope :=
  .push (.first h h.length q.full 0) (.sampleMask h k p q)

def op_fuse (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) :
    Instr τ .panel :=
  .push (.merge h k p.full q.full) (.fuseFull k p q)

def op_slice (h : Heap τ) (right : Bool) (k : Point τ) (s : Sources τ) :
    Instr τ .source :=
  .push (.clip h right k h.length s.old.full) (.sliceFull right k s.old.mask s.base)

def op_assemble (h : Heap τ) (m : Plan τ) (s : Sources τ) :
    Instr τ .panel :=
  match m with
  | .page a => .ret ⟨h,Phys.taking s a,1⟩
  | .node k l r => .push (.slice h false k s) (.halfL k l r s)

def k_boundary (k : Point τ) (out : Payload τ .border) :
    Instr τ .border :=
  .ret (some (out.1.getD k),1+out.2)

def k_balanceL (k : Point τ) (p : Ptr τ) (out : Payload τ .rope) :
    Instr τ .rope :=
  .ret (stamp (Phys.balance out.mem k p out.value) (1+out.bill))

def k_balanceR (k : Point τ) (p : Ptr τ) (out : Payload τ .rope) :
    Instr τ .rope :=
  .ret (stamp (Phys.balance out.mem k out.value p) (1+out.bill))

def k_increase (n : Nat) (out : Payload τ .rope) :
    Instr τ .rope :=
  .ret ⟨out.mem,out.value,n+out.bill⟩

def k_clipJoin (right : Bool) (k : Point τ) (p : Ptr τ) (out : Payload τ .rope) :
    Instr τ .rope :=
  let q := if right then join out.mem k out.value p else join out.mem k p out.value
  .push q (.increase (1+out.bill))

def k_seam (h : Heap τ) (k : Point τ) (p : Ptr τ) (q : Ptr τ) (out : Payload τ .first) :
    Instr τ .rope :=
  if sameTag (Phys.edge h p) out.1 then
    .push (.border h false h.length q) (.cross h p q out.2)
  else .push (join h k p q) (.increase (1+out.2))

def k_cross (h : Heap τ) (p : Ptr τ) (q : Ptr τ) (n : Nat) (out : Payload τ .border) :
    Instr τ .rope :=
  match out.1 with
  | none => .ret ⟨h,p,1+n+out.2⟩
  | some k => .push (.clip h true k h.length q) (.trimmed k p (1+n+out.2))

def k_trimmed (k : Point τ) (p : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Instr τ .rope :=
  .push (join out.mem k p out.value) (.increase (n+out.bill))

def k_fill (h : Heap τ) (right : Bool) (p : Two τ) (v : Value τ) (out : Payload τ .border) :
    Instr τ .rope :=
  match out.1 with
  | none => .ret ⟨h,.flat (some v),1+out.2⟩
  | some k => .push (.clip h right k h.length p.mask) (.dyed right k v out.2)

def k_dyed (right : Bool) (k : Point τ) (v : Value τ) (n : Nat) (out : Payload τ .rope) :
    Instr τ .rope :=
  let c := Ptr.flat (some v)
  let q := if right then Req.merge out.mem k c out.value else .merge out.mem k out.value c
  .push q (.increase (1+n+out.bill))

def k_coat (k : Point τ) (q : Two τ) (v : Value τ) (out : Payload τ .rope) :
    Instr τ .rope :=
  .push (.dye out.mem true q v) (.coated k out.value out.bill)

def k_coated (k : Point τ) (p : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Instr τ .rope :=
  .push (.merge out.mem k p out.value) (.increase (1+n+out.bill))

def k_sampleMask (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (out : Payload τ .first) :
    Instr τ .rope :=
  .push (.first h h.length q.mask 0) (.selected h k p q out.1 out.2)

def k_selected (h : Heap τ) (k : Point τ) (p : Two τ) (q : Two τ) (a : Tag τ) (n : Nat) (out : Payload τ .first) :
    Instr τ .rope :=
  let chosen := if sameTag (Phys.edge h p.full) a then Rope.pick (Phys.edge h p.mask) out.1 else none
  let task := match chosen with
    | none => Req.merge h k p.mask q.mask
    | some v => .spread h k p q v
  .push task (.increase (1+n+out.2))

def k_fuseFull (k : Point τ) (p : Two τ) (q : Two τ) (out : Payload τ .rope) :
    Instr τ .panel :=
  .push (.mask out.mem k p q) (.fuseMask out.value out.bill)

def k_fuseMask (full : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Instr τ .panel :=
  .ret ⟨out.mem,⟨out.value,full⟩,1+n+out.bill⟩

def k_sliceFull (right : Bool) (k : Point τ) (mask : Ptr τ) (base : Ptr τ) (out : Payload τ .rope) :
    Instr τ .source :=
  .push (.clip out.mem right k out.mem.length mask) (.sliceMask right k out.value base out.bill)

def k_sliceMask (right : Bool) (k : Point τ) (full : Ptr τ) (base : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Instr τ .source :=
  .push (.clip out.mem right k out.mem.length base) (.sliceBase out.value full (1+n+out.bill))

def k_sliceBase (mask : Ptr τ) (full : Ptr τ) (n : Nat) (out : Payload τ .rope) :
    Instr τ .source :=
  .ret ⟨out.mem,⟨⟨mask,full⟩,out.value⟩,n+out.bill⟩

def k_halfL (k : Point τ) (l : Plan τ) (r : Plan τ) (s : Sources τ) (out : Payload τ .source) :
    Instr τ .panel :=
  .push (.slice out.mem true k s) (.halfR k l r out.value out.bill)

def k_halfR (k : Point τ) (l : Plan τ) (r : Plan τ) (left : Sources τ) (n : Nat) (out : Payload τ .source) :
    Instr τ .panel :=
  .push (.assemble out.mem l left) (.assembledL k r out.value (1+n+out.bill))

def k_assembledL (k : Point τ) (r : Plan τ) (other : Sources τ) (n : Nat) (out : Payload τ .panel) :
    Instr τ .panel :=
  .push (.assemble out.mem r other) (.assembledR k out.value (n+out.bill))

def k_assembledR (k : Point τ) (left : Two τ) (n : Nat) (out : Payload τ .panel) :
    Instr τ .panel :=
  .push (.fuse out.mem k left out.value) (.united (n+out.bill))

def k_united (n : Nat) (out : Payload τ .panel) :
    Instr τ .panel :=
  .ret ⟨out.mem,out.value,n+out.bill⟩

end Engine
end Interval.Live
