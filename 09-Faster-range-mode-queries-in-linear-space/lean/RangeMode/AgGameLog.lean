module

public import RangeMode.AgGameChoice

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin Balance

def gameLen (p : Table) := p.requests+p.rounds

def gameLog (p : Table) (j : Nat) : Mem :=
  append p.requests (fun k => p.game.state j k)
    (fun k => if k<j then p.game.seed k else 0)

structure GameLog {I : Type} (e : Env I) (p : I → Table) (j : I → Nat) : Prop where
  saved : Cached e (fun i => gameLen (p i)) (fun i => gameLog (p i) (j i))

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {a : I → Band.Params}
  {p : I → Table} {j k s : I → Nat}

theorem GameLog.pull (h : GameLog e p j) (hf : Refines e g f) :
    GameLog g (fun i => p (f i)) (fun i => j (f i)) := ⟨h.saved.pull hf⟩

theorem GameLog.state (h : GameLog e p j) : GameState e p j := by
  constructor
  intro J g f k hf hk hu
  have ht := (h.saved.pull hf).nat hk (fun i =>
    Nat.lt_of_lt_of_le (hu i) (Nat.le_add_right ..))
  apply ht.congr
  intro i; simp [gameLog,append,hu i]

theorem GameLog.prev (h : GameLog e p j) (u : GameBoard e a p)
    (hk : Know e k) (hi : ∀ i, k i<(p i).rounds) :
    Know e (fun i => if k i<j i then (p i).game.seed (k i) else 0) := by
  have ht := h.saved.atAddress (u.requests.capSum hk u.room)
    (fun i => Nat.add_lt_add_left (hi i) _)
  apply ht.pos.congr
  intro i
  simp [gameLog,append]
  split
  · omega
  split <;> rfl

theorem GameLog.copy (h : GameLog e p j) (u : Ballot e a p j)
    (hs : Know e (fun i => (p i).game.seed (j i))) :
    Writes e (fun i => (p i).rounds)
      (fun i k => if k<j i+1 then ((p i).game.seed k : Int) else 0)
      (fun i => (p i).rounds) s := by
  apply (Writes.constant (r:=fun i k =>
    if k<j i+1 then (p i).game.seed k else 0) u.length ?_).congr
  · intro i k _; dsimp only; split <;> rfl
  constructor
  intro J g f k hf hk hi
  have hv := (h.pull hf).prev (u.toGameBoard.pull hf) hk hi
  apply (hk.eqIf (u.round.pull hf) (hs.pull hf) hv).congr
  intro i; split
  · rename_i he; rw [he,ite_eq_left (Nat.lt_succ_self _)]
  split <;> split <;> first | rfl | omega

theorem GameLog.tick (h : GameLog e p j) (u : Ballot e a p j)
    (hj : ∀ i, j i<(p i).rounds) :
    Writes e (fun i => gameLen (p i)) (fun i => gameLog (p i) (j i+1))
      (fun i => issueWork (a i) 32) s := by
  apply Writes.pin (u.seed h.state)
  intro J g f hf hs
  have b := u.pull hf
  have m := h.pull hf
  have ht i := Nat.le_trans (b.roundLimit i) (issue_groups _)
  have hy i := Nat.le_trans (ht i) (Nat.le_mul_of_pos_right _
    (Zpower_pos (a (f i)) 32))
  refine Writes.join ?_ ((m.copy b hs).mono hy)
  apply (Writes.nat (r:=fun i => (p (f i)).game.state (j (f i)+1))
    (t:=fun i => (a (f i)).Z^31) b.requests ?_).mono
  · exact fun i => scale_by _ (Nat.le_of_eq (b.req i)) (Nat.le_refl _)
  constructor
  intro K l w k hw hk hi
  exact (b.pull hw).advance (fun _ => hj _) (m.pull hw).state (hs.pull hw) hk hi

end RangeMode.AG
