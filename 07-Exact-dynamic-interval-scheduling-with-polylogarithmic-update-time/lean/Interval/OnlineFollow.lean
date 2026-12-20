module

public import Interval.OnlineLink

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Online

variable {w : Params} {a : Engine.Action τ} {xs : Jobs τ} {b c : Nat}
   {q : Reply τ} {es : List (Request τ)} {tight : Narrow w}

theorem follow (link : Link w a q c) (r : Registry (τ:=τ) w.n q.server.pool xs)
    (input : Admissible w.n xs q.server.pool es)
    (ver : Device.Verified w xs a b (script q.server.pool es))
    (run : Layout.Run w a tight (script q.server.pool es)) :
    let v := usage w q es
    let u := Device.usage w (Device.run w a) (script q.server.pool es)
    Checks w xs q es ∧ Driven w tight a q es ∧
    v.peak ≤ Layout.words w.n ∧
    v.work + v.disposal ≤ u.work + u.disposal + c + 4*es.length + q.server.pool.free.length := by
  induction es generalizing q a xs b c with
  | nil =>
    have now := snapshot link r (ops:=[]) (b:=b) ver
    refine ⟨now,⟨run,link.worker⟩,now.storage,?_⟩
    have := link.work
    simp only [usage,script,Device.usage,disposal,link.worker,List.length_nil]
    omega
  | cons e es ih =>
    obtain ⟨per,tail⟩ := input
    obtain ⟨reply,_,next⟩ := issued r per
    rw [reference] at tail
    obtain ⟨cur,rest⟩ := ver
    obtain ⟨paid,more⟩ := run
    rw [← link.worker] at rest more
    have now := snapshot link r cur
    obtain ⟨check,driven,peak,time⟩ := ih (billing r e) next tail rest more
    refine ⟨?_,⟨paid,link.worker,driven⟩,Nat.max_le.mpr ⟨now.storage,peak⟩,join_time link e es time⟩
    refine ⟨now,per,reply,?_⟩
    change Checks w (update xs e (ticket q.server.pool e).handle) (edit w q.server e) es
    rw [reference]
    exact check

end Online
end Engine
end Interval.Live
