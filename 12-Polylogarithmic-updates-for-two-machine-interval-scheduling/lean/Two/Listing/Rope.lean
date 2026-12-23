module

public import Two.Frontier.Threshold

@[expose] public section

namespace Two.Label

/-!
A secondary 2-3 tree is the concatenation of the children's sequences.
It has no unary branches. On the empty sequence use one empty leaf.
It is independent of the numerical gaps required by order maintenance.
-/
inductive Rope where
  | page (l : List Ticket)
  | two (l r : Rope)
  | three (l m r : Rope)

namespace Rope

def rank : Rope → Nat
  | page _ => 0
  | two l _ | three l _ _ => l.rank+1

def items : Rope → List Ticket
  | page l => l
  | two l r => l.items ++ r.items
  | three l m r => l.items ++ m.items ++ r.items

def low : Rope → Rope
  | page l => page l
  | two l _ | three l _ _ => l

def high : Rope → Rope
  | page l => page l
  | two _ r | three _ _ r => r

def mid : Rope → Rope
  | three _ m _ => m
  | a => a

def wide : Rope → Bool
  | three .. => true
  | _ => false

def endNode (s : Rope) := s.rank = 0

def binary (s : Rope) := s = two s.low s.high

/-- Equal depths, with a separate predicate on the pages. -/
def Good (P : List Ticket → Prop) : Rope → Prop
  | page l => P l
  | two l r => l.rank=r.rank ∧ l.Good P ∧ r.Good P
  | three l m r => l.rank=m.rank ∧ l.rank=r.rank ∧ l.Good P ∧ m.Good P ∧ r.Good P

def Level := Good (fun _ => True)

def Dense := Good (fun l => 0 < l.length ∧ Small l ∧ l.length ≤ 4)

variable {P : List Ticket → Prop} {a b c u : Rope} {d : Bool}

theorem Good.level (h : a.Good P) : a.Level := by
  unfold Level
  induction a with
  | page => trivial
  | two a b i j =>
    simp only [Good] at *
    exact ⟨h.1,i h.2.1,j h.2.2⟩
  | three a b c i j k =>
    simp only [Good] at *
    exact ⟨h.1,h.2.1,i h.2.2.1,j h.2.2.2.1,k h.2.2.2.2⟩

/-- For d=false append at the right end, for d=true prepend at the left. -/
def edge (d : Bool) (a : Rope) := if d then a.low else a.high
def other (d : Bool) (a : Rope) := if d then a.high else a.low
def pairD (d : Bool) (a b : Rope) := if d then two b a else two a b
def triD (d : Bool) (a b c : Rope) := if d then three c b a else three a b c
def sequence (d : Bool) (a b : Rope) := if d then b.items ++ a.items else a.items ++ b.items

theorem Good.edge_part (h : a.Good P) (pos : 0 < a.rank) (d : Bool) :
    (edge d a).Good P ∧ (edge d a).rank+1=a.rank := by
  cases a <;> cases d <;> simp [Good,edge,rank,low,high] at * <;> grind

theorem Good.children (h : a.Good P) (pos : 0 < a.rank) :
    a.low.rank+1=a.rank ∧ a.high.rank+1=a.rank ∧
    (a.wide=true → a.mid.rank+1=a.rank) := by
  cases a <;> simp [Good,rank,low,mid,high,wide] at * <;> grind

/-- A propagated split has exactly two children. -/
def Fits (d : Bool) (P : List Ticket → Prop) (a b u : Rope) :=
  u.Good P ∧ u.items=sequence d a b ∧
  (u.rank=a.rank ∨ u.rank=a.rank+1 ∧ u.binary)

theorem same (d : Bool) (h : a.Good P) (v : b.Good P) (e : a.rank=b.rank) :
    Fits d P a b (pairD d a b) := by
  cases d <;> simp [Fits,pairD,sequence,Good,e,h,v,rank,items,binary,low,high]

/-- The recursive result u replaces the end child of a. A split
fills an available third position, or yields two binary nodes. -/
def restore (d : Bool) (a u : Rope) : Rope :=
  let x := other d a
  if u.rank=a.rank then
    if a.wide then pairD d (pairD d x a.mid) u
    else triD d x (other d u) (edge d u)
  else
    if a.wide then triD d x a.mid u
    else pairD d x u

theorem restored (h : a.Good P) (pos : 0 < a.rank) (v : Fits d P (edge d a) b u) :
    Fits d P a b (restore d a u) := by
  have p := (h.edge_part pos d).2
  obtain ⟨g,w,e | ⟨e,t⟩⟩ := v
  · have z : u.rank ≠ a.rank := by omega
    simp only [restore,ite_eq_right z]
    cases d <;> cases a <;>
      simp [Fits,rank,Good,items,sequence,other,edge,mid,low,high,wide,
        pairD,triD,g,List.append_assoc] at * <;> simp_all [List.append_assoc] <;> grind
  · have z : u.rank=a.rank := by omega
    simp only [restore,ite_eq_left z]
    obtain ⟨l,r,rfl⟩ : ∃ l r, u = two l r := ⟨_,_,t⟩
    cases d <;> cases a <;>
      simp [Fits,rank,Good,items,sequence,other,edge,mid,low,high,wide,
        pairD,triD,binary,List.append_assoc] at *
    · exact ⟨by grind,w⟩
    · exact ⟨by grind,w⟩
    · exact ⟨by grind,by rw [← List.append_assoc,w,List.append_assoc],z⟩
    · exact ⟨by grind,by rw [← List.append_assoc,w,List.append_assoc],Or.inr z⟩

def grow (d : Bool) (b : Rope) : Nat → Rope → Rope
  | 0, a => pairD d a b
  | n+1, a => restore d a (grow d b n (edge d a))

theorem grow_ok (d : Bool) {n : Nat} (h : a.Good P) (v : b.Good P)
    (e : a.rank=b.rank+n) : Fits d P a b (grow d b n a) := by
  induction n generalizing a with
  | zero => rw [grow]; exact same d h v e
  | succ n ih =>
    obtain ⟨r,t⟩ := h.edge_part (by omega) d
    rw [grow]
    exact restored h (by omega) (ih r (by omega))

def join (a b : Rope) :=
  if b.rank ≤ a.rank then grow false b (a.rank-b.rank) a
  else grow true a (b.rank-a.rank) b

theorem joined (h : a.Good P) (v : b.Good P) :
    (join a b).Good P ∧ (join a b).items=a.items++b.items ∧
    (join a b).rank ≤ max a.rank b.rank + 1 := by
  unfold join
  split
  · obtain ⟨r,t,z⟩ := grow_ok false (n:=a.rank-b.rank) h v (by omega)
    exact ⟨r,t,by rcases z with f|f <;> omega⟩
  · obtain ⟨r,t,z⟩ := grow_ok true (n:=b.rank-a.rank) v h (by omega)
    exact ⟨r,t,by rcases z with f|f <;> omega⟩

end Rope
end Two.Label
