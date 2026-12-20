module

public import Interval.LiveSpatial

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

/-- Compute the path and changed tree in the same descent. The
superseded path and rebuilt subtree are released afterwards. Each
path step reserves a new vertex and a list cell for its direction. -/
def inserting (x : Token τ) : Tree τ → Proc (Tree.Growth τ × Path)
  | .empty => ⟨(⟨Tree.fork x .empty .empty,[]⟩,[]),.hold 1 leaf⟩
  | .node n y l r =>
    let t := Tree.node n y l r
    if x < y then
      if 4*(l.size+1) > 3*(n+1) then
        let z := replaceTree t x
        ⟨(z.value,[]),call z.code⟩
      else
        let z := inserting x l
        ⟨(⟨Tree.fork y z.value.1.tree r,z.value.1.moved⟩,true::z.value.2),
          call (.hold 2 z.code)⟩
    else
      if 4*(r.size+1) > 3*(n+1) then
        let z := replaceTree t x
        ⟨(z.value,[]),call z.code⟩
      else
        let z := inserting x r
        ⟨(⟨Tree.fork y l z.value.1.tree,z.value.1.moved⟩,false::z.value.2),
          call (.hold 2 z.code)⟩

theorem inserting_ok {t : Tree τ} (bal : t.balanced) (x : Token τ) :
    Meets (inserting x t) (t.insert x,path x t)
      (t.insertTicks x) (9*(t.size+1)) := by
  induction t with
  | empty => exact ⟨rfl,Nat.le_refl _,show 2 ≤ 9 by decide⟩
  | node n y l r il ir =>
    obtain ⟨e,u,v⟩ := replaceTree_ok bal x
    obtain ⟨size,_,_,bl,br⟩ := bal
    obtain ⟨le,lt,lh⟩ := il bl
    obtain ⟨re,rt,rh⟩ := ir br
    rw [inserting,Tree.insert,path,Tree.insertTicks]
    split <;> split <;>
      simp only [e,le,re,Tree.size.eq_2] at * <;>
      exact ⟨rfl,by simp only [call_time,Trace.time]; omega,
        by simp only [call_high,Trace.high]; omega⟩

/-- The unchanged opposite child is shared, and only the old selected
path up to and including the rebuilt region needs to be cleared. -/
def retire : Tree τ → Path → Trace
  | .empty,_ => .done
  | .node _ _ l r,[] => call (retire l [] ⋄ retire r [])
  | .node _ _ l _,true::a => call (retire l a)
  | .node _ _ _ r,false::a => call (retire r a)

theorem retire_all {t : Tree τ} (bal : t.balanced) :
    (retire t []).time = t.size ∧ (retire t []).high ≤ t.size := by
  induction t with
  | empty => exact ⟨rfl,Nat.le_refl _⟩
  | node n y l r il ir =>
    obtain ⟨size,_,_,bl,br⟩ := bal
    obtain ⟨a,b⟩ := il bl
    obtain ⟨c,d⟩ := ir br
    simp only [retire,call_time,Trace.time,call_high,Trace.high,Tree.size.eq_2]
    omega

theorem retire_ok {t : Tree τ} (bal : t.balanced) (x : Token τ) :
    (retire t (path x t)).time = (path x t).length + (t.insert x).moved.length ∧
      (retire t (path x t)).high ≤ (retire t (path x t)).time ∧
      (retire t (path x t)).time ≤ t.size := by
  induction t with
  | empty => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
  | node n y l r il ir =>
    have length := bal.length
    obtain ⟨whole,space⟩ := retire_all bal
    obtain ⟨size,_,_,bl,br⟩ := bal
    obtain ⟨le,lt,lh⟩ := il bl
    obtain ⟨re,rt,rh⟩ := ir br
    rw [path,Tree.insert]
    split <;> split
    · simp only [whole,Tree.rebuild,length,List.length_nil,Nat.zero_add,space,Nat.le_refl,and_self]
    · simp only [retire,call_time,call_high,List.length_cons,Tree.size.eq_2]; omega
    · simp only [whole,Tree.rebuild,length,List.length_nil,Nat.zero_add,space,Nat.le_refl,and_self]
    · simp only [retire,call_time,call_high,List.length_cons,Tree.size.eq_2]; omega

end Eval
end Interval.Live
