module

public import Interval.LiveLocatorLoop

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace Eval

def observe (t : Rope τ) (s : Locator τ) (x : Point τ) : Proc (Value τ) :=
  let p := point x t
  match p.value with
  | some v => ⟨v,p.code⟩
  | none =>
    let q := locate x s
    let v := match q.value with
      | none => ⟨0,x⟩
      | some y => (⟨1,y⟩ : Value τ)
    ⟨v,p.code ⋄ q.code⟩

theorem observe_ok (t : Rope τ) (s : Locator τ) (x : Point τ) :
    Visits (observe t s x) (Live.get t s x) (getCost t s x) := by
  obtain ⟨a,b,c⟩ := point_ok x t
  obtain ⟨d,e,f⟩ := locate_ok x s
  simp only [observe,a,d,Live.get,Locator.lookup,getCost]
  cases Rope.get x t with
  | none => exact ⟨rfl,by simp [Trace.time,b,e],by simp only [Trace.high]; omega⟩
  | some v => exact ⟨rfl,by simp [b],c⟩

def inspectFace (u : Face τ) (x : Point τ) := observe u.table.full u.starts x

theorem face_ok (u : Face τ) (x : Point τ) :
    Visits (inspectFace u x) (u.read x) (u.ticks x) :=
  observe_ok ..

def readCount (s : Frames τ) : Proc Nat :=
  let a := observe (current s).top (current s).starts .bot
  ⟨a.value.count,a.code⟩

theorem count_ok (s : Frames τ) : Visits (readCount s) (report s) (reportCost s) := by
  obtain ⟨a,b,c⟩ := observe_ok (current s).top (current s).starts .bot
  exact ⟨congrArg Value.count a,b,c⟩

def tail (s : Locator τ) (k : Nat) (z : Point τ) : Proc (Point τ) :=
  if k = 0 then output (later s.limit z) else earlier z s .bot

theorem tail_ok (s : Locator τ) (k : Nat) (z : Point τ) :
    Visits (tail s k z) (s.tailSearch k z) (if k = 0 then 1 else (s.before z).2) := by
  unfold tail Locator.tailSearch
  split
  · exact output_ok _
  · have eq : later .bot (s.before z).1 = (s.before z).1 := by
      cases (s.before z).1 <;> rfl
    have := earlier_ok z s .bot
    rwa [eq] at this

def seekFace (u : Face τ) (k : Nat) (z : Point τ) : Proc (Point τ) :=
  if 2 ≤ k then inverse k z u.table.full .bot
  else
    let a := inverse 1 .bot u.table.full .bot
    let b := tail u.starts k z
    ⟨later a.value b.value,a.code ⋄ b.code⟩

theorem seekFace_ok (u : Face τ) (k : Nat) (z : Point τ) :
    Visits (seekFace u k z) (u.seek k z) (searchCost u.table.full u.starts k z) := by
  simp only [seekFace,Face.seek,Live.search,searchCost,Rope.search]
  split
  · exact inverse_ok ..
  · obtain ⟨a,b,c⟩ := inverse_ok 1 .bot u.table.full .bot
    obtain ⟨d,e,f⟩ := tail_ok u.starts k z
    exact ⟨by simp only [a,d],by simp only [Trace.time,b,e],by simp only [Trace.high]; omega⟩

def ask (u : Face τ) (a b : Point τ) (i j : Value τ) : Proc (Option (Point τ)) :=
  if i.count = 0 then output none
  else if i.count = 1 then
    let p := locate i.last u.ends
    ⟨p.value.filter (fun k => !(j.last.lt k)),.visit ⋄ p.code⟩
  else
    let p := span a b u.table.mask
    ⟨p.value.map Value.last,.visit ⋄ p.code⟩

theorem ask_ok (u : Face τ) (a b : Point τ) (i j : Value τ) :
    Visits (ask u a b i j) (u.ask a b i j) (u.askCost a b i) := by
  unfold ask Face.ask Face.askCost Face.oneProbe
  split
  · exact output_ok _
  split
  · obtain ⟨x,y,z⟩ := locate_ok i.last u.ends
    exact ⟨by simp only [x],by simp only [Trace.time,y],by simp [Trace.high,z]⟩
  · obtain ⟨x,y,z⟩ := span_ok a b u.table.mask
    exact ⟨by simp only [x],by simp only [Trace.time,y],by simp [Trace.high,z]⟩

end Eval
end Interval.Live
