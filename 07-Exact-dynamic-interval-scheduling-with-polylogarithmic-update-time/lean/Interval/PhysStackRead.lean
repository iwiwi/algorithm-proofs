module

public import Interval.PhysStack

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

def ownerSearch (h : Heap τ) (i : Job τ.T) : Tree τ → Ptr τ → Proc Bool
  | .empty,p => output (decide (count h p ≠ 0))
  | .node _ x l r,p =>
    if leftOf x i then descend (ownerSearch h i l (load h p).a)
    else descend (ownerSearch h i r (load h p).b)

def collect (h : Heap τ) : Nat → Ptr τ → Proc (Pool τ.T)
  | 0,_ => .pure []
  | i+1,p =>
    match peekF h p with
    | none => .pure []
    | some b =>
      let a := enumerate h (h.length+1) b.patch.bag
      let r := collect h i b.next
      let n := a.value.length
      ⟨a.value++r.value,call (a.code ⋄ .hold n r.code ⋄
        .hold (2*n+r.value.length) (scanList a.value))⟩

def readCount (h : Heap τ) (p : Ptr τ) : Proc Nat :=
  let s := current h p
  let a := observe h (s.page h) s.starts .bot
  ⟨a.value.count,a.code⟩

variable {B k : Nat} {h : Heap τ} {p : Ptr τ} {o : Owner τ} {s : Frames τ}

theorem ownerSearch_eq (a : NamesO h p o) (i : Job τ.T) (t : Tree τ) :
    ownerSearch h i t p = Eval.ownerSearch i t o := by
  induction t generalizing p o with
  | empty => simp only [ownerSearch,Eval.ownerSearch,count_eq a]
  | node _ _ _ _ il ir =>
    simp only [ownerSearch,Eval.ownerSearch,il (owner_left a),ir (owner_right a)]

theorem collect_eq (ok : Clean B h) (root : NamesF h p s) (f : level p < k) :
    collect h k p = Eval.collect s := by
  induction s generalizing p k with
  | nil =>
    cases k <;> simp only [collect,Eval.collect,peek_nil root]
  | cons b bs ih =>
    cases k with
    | zero => omega
    | succ i =>
      obtain ⟨v,e,_,_,a,r,len⟩ := unpack ok root f
      simp only [collect,Eval.collect,e,ih r len,
        enumerate_eq ok.order a.bag (ample a.bag)]

theorem readCount_eq (ord : RAM.Ordered h) (root : NamesF h p s) :
    readCount h p = Eval.readCount s := by
  have a := current_ok root
  simp only [readCount,Eval.readCount,observe_eq ord a.page a.starts]

end Phys
end Interval.Live
