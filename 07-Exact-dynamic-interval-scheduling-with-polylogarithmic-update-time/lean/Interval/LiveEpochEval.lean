module

public import Interval.LiveStageEval

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

def opening (w : Params) (xs : Pool τ.T) : Proc (Packet (Core τ)) :=
  let a := setup w xs
  let b := construct w none a.value.1 xs .empty
  ⟨⟨⟨a.value.1,[⟨w.w+1,b.value.out⟩],a.value.2⟩,1+b.value.heap⟩,
    call (a.code ⋄ .hold xs.length b.code)⟩

theorem setup_slack (w : Params) (xs : Pool τ.T) :
    1+(setup w xs).code.time ≤ Meter.setup w xs.length ((arrange xs).map finish) := by
  obtain ⟨a,s,_⟩ := ordered_ok xs
  have t := (selectTree_ok xs.length ((arrange xs).map finish)).ticks
  have r := (tabulate_ok w xs).ticks
  have len := (arrange_perm xs).length_eq
  simp only [setup,a,call_time,Trace.time,scan_time,len,r,Meter.setup]
  omega

theorem opening_ok (w : Params) (xs : Pool τ.T) (len : xs.length ≤ w.n) :
    Finished w (opening w xs) (beginEpoch w xs) (extra w) := by
  obtain ⟨a,_,h⟩ := setup_ok w xs
  have t := setup_slack w xs
  obtain ⟨e,u,v⟩ := construct_ok w none (initial xs) xs .empty
  unfold initial at e
  simp only [opening,a,e,initial,beginEpoch]
  refine ⟨rfl,?_,?_⟩
  · simp only [call_time,Trace.time,initial] at u ⊢
    omega
  · simp only [call_high,Trace.high,initial,localSpace,extra] at v ⊢
    omega

def resetting (w : Params) (u : Core τ) : Proc (Packet (Core τ)) :=
  let a := collect u.frames
  let b := opening w a.value
  ⟨b.value,call (a.code ⋄ b.code)⟩

def refreshing (u : Core τ) : Proc (Packet (Core τ)) :=
  let a := evacuating u.tree u.frames
  ⟨⟨⟨u.tree,a.value.out,u.slots⟩,a.value.heap⟩,a.code⟩

theorem refreshing_ok (w : Params) (u : Core τ) :
    Finished w (refreshing u) (refresh u) (extra w+1) := by
  obtain ⟨a,b,c⟩ := evacuating_ok u.tree u.frames
  simp only [refreshing,refresh,a]
  exact ⟨rfl,Nat.le_of_eq b,by simp only [localSpace]; omega⟩

theorem resetting_ok {w : Params} {xs : Pool τ.T} {u : Core τ} {a c : Nat} {X : Times τ}
    (active : Active w X a u xs c) (age : a ≤ w.n) :
    Finished w (resetting w u) (reset w u) (extra w+1) := by
  obtain ⟨p,_,chain,_,_⟩ := active.ledger
  have len : (members u.frames).length ≤ w.n :=
    Nat.le_trans (Nat.le_of_eq active.contents.length_eq) active.valid.2.1
  have short := active.layout.length
  have pos : 1 ≤ listing u.frames := by cases u.frames <;> simp [listing] <;> omega
  obtain ⟨e,t,h⟩ := collect_ok (from_chain chain (active.short age))
  obtain ⟨b,v,q⟩ := opening_ok w (members u.frames) len
  simp only [resetting,reset,e]
  exact ⟨b,by simp only [call_time,Trace.time,t]; omega,
    by simp only [call_high,Trace.high,extra,line,Direct.height,localSpace] at *; omega⟩

end Eval
end Interval.Live
