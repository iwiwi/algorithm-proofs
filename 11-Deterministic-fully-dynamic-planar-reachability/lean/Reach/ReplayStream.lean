module
public import Reach.ReplayEngine

@[expose] public section

/-! The output list produced by runCommands has one entry per operation, with exactly the requested answer on queries. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open Process Poll
variable {g : Source} {A : Arcs} {u : Cmd} {L : List Cmd} {R a b h n : Nat}
  {Z : Rails.Overlay} {x y : Nat}

open Model
variable {G : Graph n} {M : Engine} {o : Op n} {L : List (Fin n × Fin n)}

theorem Tracks.write (r : Tracks G M) (k : o.kind ≠ .ask) (e : planar (after G o)) :
    Tracks (after G o) (applyCmd M (showOp o)).1 ∧ reports G o (applyCmd M (showOp o)).2 := by
  obtain ⟨A,d,z,H,rfl,h,w,l,q⟩ := r
  let g : Source := ⟨n,A,d,z⟩
  rw [l] at q
  rw [applyCmd,ite_eq_right (mt (query_tag o).mp k),reports,ite_eq_right k,w,l,List.length_map,show (layout g).n = n from rfl]
  by_cases b : H.length + 1 = period n
  · rw [ite_eq_left b]
    refine ⟨?_,rfl⟩
    obtain ⟨B,u,v,a⟩ := replay_typed A (o::H)
    change Tracks (applied A (o::H)) (init n (Process.replay (Word.raw A) ((o::H).map showOp)))
    rw [u,←a]
    exact tracks_init v (a.symm ▸ e)
  rw [ite_eq_right b]
  exact ⟨⟨A,d,z,o::H,rfl,by simp; omega,rfl,rfl,q.step (typed g (o::H))⟩,rfl⟩

theorem Tracks.step (r : Tracks G M) (e : planar (after G o)) :
    Tracks (after G o) (applyCmd M (showOp o)).1 ∧ reports G o (applyCmd M (showOp o)).2 := by
  by_cases k : o.kind = .ask
  · obtain ⟨d,y⟩ := r.read k
    rw [d,after,k]
    exact ⟨r,y⟩
  exact r.write k e

theorem Tracks.all (r : Tracks G M) (l : List (Op n)) (h : admissible G l) :
    matchesAll G l (runCommands M (l.map showOp)) := by
  induction l generalizing G M with
  | nil => exact True.intro
  | cons o l ih =>
    rw [List.map_cons,runCommands]
    obtain ⟨x,y⟩ := r.step (o:=o) h.1
    exact ⟨y,ih x h.2⟩

theorem native_stream (d : L.Nodup) (z : planar (inputGraph L)) (l : List (Op n))
    (a : admissible (inputGraph L) l) :
    matchesAll (inputGraph L) l (runCommands (init n (Word.raw L)) (l.map showOp)) :=
  (tracks_init d z).all l a

end Reach.Replay
