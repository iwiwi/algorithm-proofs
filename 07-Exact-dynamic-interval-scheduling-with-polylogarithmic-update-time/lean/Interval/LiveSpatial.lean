module

public import Interval.LiveMedianSpace

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

/-- The caller keeps the old spatial tree. The left result is kept
through traversal of the right. Append copies only its left side. -/
def flatten : Tree τ → Proc (List (Token τ))
  | .empty => .pure []
  | .node _ x l r =>
    let a := flatten l
    let b := flatten r
    ⟨a.value ++ x::b.value,call (a.code ⋄ .hold l.size b.code ⋄
      .hold (2*l.size+1+r.size) (scanList a.value))⟩

theorem flatten_ok {t : Tree τ} (bal : t.balanced) :
    Exact (flatten t) t.elements t.flatTicks (3*t.size+1) := by
  induction t with
  | empty => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | node n x l r il ir =>
    obtain ⟨size,_,_,bl,br⟩ := bal
    obtain ⟨le,lt,lh⟩ := il bl
    obtain ⟨re,rt,rh⟩ := ir br
    simp only [flatten,Tree.elements,Tree.flatTicks,le,re,Tree.size.eq_2]
    refine ⟨rfl,?_,?_⟩
    · simp only [call_time,Trace.time,lt,rt,scan_time,bl.length,Nat.add_assoc]
    · simp only [call_high,Trace.high,scan_high]
      omega

/-- Write an entire fresh list, including the unchanged suffix. -/
def inject (x : Token τ) : List (Token τ) → Proc (List (Token τ))
  | [] => .pure [x]
  | y::ys =>
    if x < y then
      let z := duplicate ys
      ⟨x::y::z.value,call z.code⟩
    else
      let z := inject x ys
      ⟨y::z.value,call z.code⟩

theorem inject_ok (x : Token τ) (xs : List (Token τ)) :
    Exact (inject x xs) (OrderedKeys.inject x xs) (xs.length+1) (xs.length+1) := by
  induction xs with
  | nil => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | cons y ys ih =>
    rw [inject,OrderedKeys.inject,List.length_cons]
    split
    · exact ⟨rfl, by simp [duplicate,Nat.add_comm], by simp [duplicate]⟩
    · obtain ⟨a,b,c⟩ := ih
      exact ⟨by simp only [a],by simp only [call_time,b]; omega,by simp only [call_high]; omega⟩

def replaceTree (t : Tree τ) (x : Token τ) : Proc (Tree.Growth τ) :=
  let a := flatten t
  let b := inject x a.value
  let z := selectTree b.value.length b.value
  ⟨⟨z.value,a.value⟩,call (a.code ⋄
    .hold (2*t.size+1) b.code ⋄
    .hold t.size (.hold (t.size+1) (scanList b.value) ⋄ z.code))⟩

theorem replaceTree_ok {t : Tree τ} (bal : t.balanced) (x : Token τ) :
    Meets (replaceTree t x) (t.rebuild x) (t.rebuildTicks x) (8*(t.size+1)) := by
  obtain ⟨a,b,c⟩ := flatten_ok bal
  obtain ⟨e,g,h⟩ := inject_ok x t.elements
  let xs := OrderedKeys.inject x t.elements
  obtain ⟨eq,time,space⟩ := selectTree_ok xs.length xs
  have len : xs.length = t.size+1 := by
    rw [← bal.length]
    exact (OrderedKeys.inject_perm _ _).length_eq
  simp only [replaceTree,Tree.rebuild,Tree.rebuildTicks,a,e]
  unfold xs at *
  refine ⟨by simp only [eq],?_,?_⟩
  · simp only [call_time,Trace.time,b,g,scan_time]; omega
  · simp only [call_high,Trace.high,scan_high]
    have := bal.length
    omega

end Eval
end Interval.Live
