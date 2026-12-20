module

public import Interval.OnlineWorker

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Online

structure Link (w : Params) (a : Engine.Action τ) (q : Reply τ) (extra : Nat) : Prop where
  worker : q.server.core = (Device.run w a).state
  answer : q.answer = (Device.run w a).answer
  work : q.work ≤ (Device.run w a).work + extra
  space : q.peak ≤ (Device.run w a).peak + 4096*(9+3*w.n)

variable {w : Params} {a : Engine.Action τ} {xs : Jobs τ} {b c : Nat}
   {q : Reply τ} {es : List (Request τ)} {tight : Narrow w}

theorem open_link {data : List (Span τ)} (size : data.length ≤ w.n) :
    Link w (.start (initial data)) (start w data) (2*data.length+3) := by
  obtain ⟨_,_,len,time,peak⟩ := loading data 0
  refine ⟨rfl,rfl,?_,?_⟩ <;> simp only [start,Device.start,initial] <;> omega

theorem one (p : PoolState) (e : Request τ) :
    transfer p e ≤ 1 ∧ (ticket p e).pool.free.length ≤ p.free.length+1 := by
  obtain ⟨i,_|⟨k,s⟩⟩ := p <;> cases e <;>
    simp [transfer,ticket,release,issue] <;> omega

theorem billing (r : Registry (τ:=τ) w.n q.server.pool xs) (e : Request τ) :
    Link w (.edit q.server.core (ticket q.server.pool e).edit) (edit w q.server e) 3 := by
  have top := PoolOk.high r
  have len := PoolOk.length r
  have := (one q.server.pool e).1
  refine ⟨rfl,rfl,?_,?_⟩ <;> simp only [edit,Device.edit] <;> omega

theorem snapshot {ops : List (Edit τ.T)} (link : Link w a q c)
    (r : Registry (τ:=τ) w.n q.server.pool xs) (cur : Device.Current w xs a b ops) :
    Snapshot w.n xs q := by
  refine ⟨r,?_,?_,?_⟩
  · rw [link.answer]; exact cur.exactAnswer
  · rw [read,link.worker,link.answer]; exact cur.constantRead
  · have := link.space
    have := cur.peak
    have := w.pos
    simp only [Layout.words,Device.limit,Engine.limit,K] at *
    omega

theorem join_time (link : Link w a q c) (e : Request τ)
    (s : List (Request τ))
    (tail : let z := edit w q.server e
            let a' := Engine.Action.edit q.server.core (ticket q.server.pool e).edit
            let v := usage w z s
            let u := Device.usage w (Device.run w a') (script z.server.pool s)
            v.work + v.disposal ≤ u.work + u.disposal + 3 + 4*s.length + z.server.pool.free.length) :
    let v := usage w q (e::s)
    let u := Device.usage w (Device.run w a) (script q.server.pool (e::s))
    v.work + v.disposal ≤ u.work + u.disposal + c + 4*(e::s).length + q.server.pool.free.length := by
  have increase := (one q.server.pool e).2
  have := link.work
  simp only [usage,edit,script,Device.usage,Device.edit,List.length_cons,← link.worker] at tail ⊢
  omega

end Online
end Engine
end Interval.Live
