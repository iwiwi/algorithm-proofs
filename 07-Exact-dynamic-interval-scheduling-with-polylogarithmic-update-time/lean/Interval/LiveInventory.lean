module

public import Interval.LiveSetup

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

inductive Counted : Nat → Owner τ → Prop where
  | empty (h) : Counted h .empty
  | one (h i) : Counted h (.one i)
  | pair {h l r} : Counted h l → Counted h r → Counted (h+1) (.pair l r)

variable {h d : Nat} {l r u : Owner τ} {t : Tree τ} {xs : Pool τ.T}

theorem Counted.up (a : Counted h u) (b : h ≤ d) : Counted d u := by
  induction a generalizing d with
  | empty => exact .empty _
  | one => exact .one ..
  | pair _ _ il ir =>
    cases d with
    | zero => omega
    | succ => exact .pair (il (by omega)) (ir (by omega))

theorem Counted.left (a : Counted h u) : Counted h u.left := by
  cases a with
  | empty | one => exact .empty _
  | pair l _ => exact l.up (Nat.le_succ _)

theorem Counted.right (a : Counted h u) : Counted h u.right := by
  cases a with
  | empty | one => exact .empty _
  | pair _ r => exact r.up (Nat.le_succ _)

theorem counted (a : Owner.Fits t xs u) (b : t.height ≤ h) : Counted h u := by
  induction t generalizing h xs u with
  | empty =>
    rcases a with ⟨rfl,_⟩|⟨_,rfl,_⟩
    · exact .empty _
    · exact .one ..
  | node n x l r il ir =>
    rw [Tree.height] at b
    rcases a.1 with z|z
    · rw [z]; exact .empty _
    cases h with
    | zero => omega
    | succ h =>
      rw [z]
      exact .pair (il a.left (by omega)) (ir a.right (by omega))

theorem Counted.length (a : Counted h u) : u.jobs.length = u.count := by
  induction a with
  | empty => rfl
  | one => rfl
  | pair _ _ il ir =>
    rw [Owner.pair,Owner.jobs,Owner.count]
    split
    · simp only [List.length_nil]; omega
    · rw [List.length_append,il,ir]

def inventory (h : Nat) : Frames τ → Prop
  | [] => True
  | b::bs => Counted h b.patch.bag ∧ inventory h bs

variable {X : Times τ} {a c : Nat} {s : Frames τ}

theorem from_chain (ch : Chain X t a s xs c) (short : t.height ≤ h) : inventory h s := by
  induction s generalizing a xs c with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨_,_,_,_,_,base,layer,_⟩ := ch
    exact ⟨counted layer.here.payload short,ih base⟩

/-- Clear a zero-count subtree in one case. For a positive count,
hold the left result across the right call and copy the left segment. -/
def enumerate : Owner τ → Proc (Pool τ.T)
  | .empty => .pure []
  | .one i => ⟨[i],.hold 1 leaf⟩
  | .node n l r =>
    if n = 0 then .pure []
    else
      let a := enumerate l
      let b := enumerate r
      ⟨a.value++b.value,call (a.code ⋄ .hold a.value.length b.code ⋄
        .hold (2*a.value.length+b.value.length) (scanList a.value))⟩

theorem enumerate_ok (ok : Counted h u) :
    Exact (enumerate u) u.jobs u.cost (1+h+2*u.count) := by
  induction ok with
  | empty => exact ⟨rfl,rfl,by simp [enumerate,Proc.pure,Owner.count]⟩
  | one => exact ⟨rfl,rfl,by simp [enumerate,Trace.high,Owner.count]⟩
  | @pair h l r left right il ir =>
    obtain ⟨le,lt,lh⟩ := il
    obtain ⟨re,rt,rh⟩ := ir
    rw [Owner.pair,enumerate,Owner.jobs,Owner.cost,Owner.count]
    split
    · exact ⟨rfl,rfl,by simp only [Proc.pure,leaf_high]; omega⟩
    · simp only [le,re,left.length,right.length]
      exact ⟨rfl,by simp only [call_time,Trace.time,lt,rt,scan_time,left.length,Nat.add_assoc],
        by simp only [call_high,Trace.high,scan_high]; omega⟩

def collect : Frames τ → Proc (Pool τ.T)
  | [] => .pure []
  | b::bs =>
    let a := enumerate b.patch.bag
    let r := collect bs
    ⟨a.value++r.value,call (a.code ⋄ .hold a.value.length r.code ⋄
      .hold (2*a.value.length+r.value.length) (scanList a.value))⟩

theorem collect_ok (ok : inventory h s) :
    Exact (collect s) (members s) (listing s) (1+h+s.length+2*(members s).length) := by
  induction s with
  | nil => exact ⟨rfl,rfl,by simp [collect,Proc.pure,members]⟩
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := ok
    obtain ⟨a,t,p⟩ := enumerate_ok head
    obtain ⟨e,u,q⟩ := ih tail
    simp only [collect,members,Frame.items,listing,a,e,List.length_append,
      List.length_cons,head.length]
    exact ⟨rfl,by simp only [call_time,Trace.time,t,u,scan_time,head.length]; omega,
      by simp only [call_high,Trace.high,scan_high]; omega⟩

end Eval
end Interval.Live
