module

public import Interval.LiveCarryEval

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

def extra (w : Params) := 64*(w.n+1)+32*line w

def adding (w : Params) (s : Core τ) (i : Job τ.T) : Proc (Packet (Core τ)) :=
  let a := route w s.tree s.slots i
  let t := a.value.1
  let v := reframing w a.value.2.1 t s.frames
  let z := completing w t a.value.2.2 [i] v
  ⟨z.value,call (a.code ⋄ .hold (2*(s.tree.size+1)+1) z.code)⟩

def removing (w : Params) (s : Core τ) (k : Nat) : Proc (Packet (Core τ)) :=
  let a := lookup s.slots w.w k
  match a.value with
  | none => ⟨⟨s,0⟩,call a.code⟩
  | some i =>
    let b := assign s.slots none w.w i.key
    let z := completing w s.tree b.value [] (popping w s.tree i s.frames)
    ⟨z.value,call (a.code ⋄ b.code ⋄ z.code)⟩

def staging (w : Params) (s : Core τ) : Edit τ.T → Proc (Packet (Core τ))
  | .put i => adding w s i
  | .del k => removing w s k

variable {w : Params} {s : Core τ} {X : Times τ} {xs : Pool τ.T}
  {i : Job τ.T} {age money : Nat} {e : Edit τ.T}

theorem adding_ok (world : World w X) (a : Active w X age s xs money)
    (young : age < w.n) (known : Known X i) :
    Finished w (adding w s i) (put w s i) (extra w) := by
  obtain ⟨p,c,chain,perm,_⟩ := a.ledger
  have short := a.short (Nat.le_of_lt young)
  have size := a.size
  let g := s.tree.insert (finish i)
  let z := path (finish i) s.tree
  have good := Tree.insert_good (finish i) a.balanced chain.zone.axis.order
  have sz : g.tree.size ≤ 2*w.n := by rw [show g.tree.size = _ from good.size]; omega
  have small := short_tree w good.shape sz
  obtain ⟨_,_,base,_⟩ := reframe_bound world (path_changes (finish i) s.tree)
    (chain.zone.grow known good) chain short small a.balanced good.shape sz a.layout
  have ev := reframing_ok w z g.tree s.frames (from_chain chain short)
  obtain ⟨e,t,h⟩ := completing_ok g.tree (s.slots.set (some i) w.w i.key)
    [i] ev (from_chain base small)
  obtain ⟨f,u,v⟩ := route_ok w a.balanced s.slots i
  have slack := route_slack w a.balanced s.slots i
  simp only [adding,f,put]
  refine ⟨e,?_,?_⟩
  · simp only [call_time,Trace.time,finishStage,z,g,Meter.putPrice] at *
    omega
  · simp only [call_high,Trace.high,finishStage,extra,Direct.height,line,z,g] at *
    omega

theorem removing_ok (world : World w X) (a : Active w X age s xs money)
    (young : age < w.n) (mem : i ∈ xs) :
    Finished w (removing w s i.key) (del w s i) (extra w) := by
  obtain ⟨p,c,chain,perm,_⟩ := a.ledger
  have short := a.short (Nat.le_of_lt young)
  have size := a.size
  have keys : Unique p := (perm.symm.map _).nodup a.valid.1
  have exc := unique_removal keys (perm.symm.subset mem)
  obtain ⟨_,_,base,_⟩ := pop_ok world short a.balanced (by omega) a.layout
    (Nat.zero_le _) chain exc
  obtain ⟨e,t,h⟩ := popping_ok w s.tree i s.frames
  have start : FramesDone w (popping w s.tree i s.frames) (pop w s.tree i s.frames)
      (Direct.height w.w) := ⟨e,Nat.le_of_eq t,by unfold localSpace at *; omega⟩
  obtain ⟨f,u,v⟩ := completing_ok s.tree (s.slots.set none w.w i.key) []
    start (from_chain base short)
  obtain ⟨k,kt,kh⟩ := lookup_ok s.slots w.w i.key
  obtain ⟨d,dt,dh⟩ := assign_ok s.slots none w.w i.key
  simp only [removing,k,a.slots.get a.valid mem,d,del]
  refine ⟨f,?_,?_⟩
  · simp only [call_time,Trace.time,kt,dt,finishStage,line] at *
    omega
  · simp only [call_high,Trace.high,finishStage,extra,Direct.height,line] at *
    omega

theorem staging_ok (world : World w X) (a : Active w X age s xs money)
    (young : age < w.n) (legal : Legal w.n xs e) (covered : Covered X e) :
    Finished w (staging w s e) (stage w s e) (extra w) := by
  cases e with
  | put i => exact adding_ok world a young covered
  | del k =>
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp legal
    rw [stage,a.slots.get a.valid mem]
    exact removing_ok world a young mem

end Eval
end Interval.Live
