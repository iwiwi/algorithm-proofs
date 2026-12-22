module

public import RangeMode.AgGameLog

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin Balance

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {a : I → Band.Params}
  {p : I → Table} {j k s n : I → Nat} {v : I → Mem}

theorem GameBoard.logLength (h : GameBoard e a p) (i : I) : gameLen (p i)≤2*issueCount (a i) := by
  unfold gameLen
  have := Nat.le_trans (h.roundLimit i) (issue_groups _); rw [h.req]; omega

theorem GameBoard.logSpace (h : GameBoard e a p) (i : I) : gameLen (p i)≤2*(a i).W :=
  Nat.le_trans (h.logLength i) (Nat.mul_le_mul_left _ (issue_space _))

theorem GameBoard.logTime (h : GameBoard e a p) (i : I) : gameLen (p i)≤surveyWork (a i) :=
  survey_chunk _ (Nat.le_trans (h.logSpace i) (Nat.mul_le_mul_right _ (by decide)))

theorem GameBoard.empty (h : GameBoard e a p) :
    Writes e (fun i => gameLen (p i)) (fun i => gameLog (p i) 0) (fun i => gameLen (p i)) s := by
  have hd (m : I → Nat) (hm : Know e m) : Writes e m (fun _ _ => 0) m s :=
    Writes.constant (r:=fun _ _ => 0) hm ⟨fun _ _ _ => Know.zero _⟩
  apply ((hd _ h.requests).append (hd _ h.length)).congr
  intro i k _
  simp [gameLog,append,Game.state]

structure Balloting (e : Env I) (a : I → Band.Params) (p : I → Table) : Prop
    extends GameBoard e a p where
  ballot : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
    Refines e g f → Know g j → (∀ i, j i<(p (f i)).rounds) →
    Ballot g (fun i => a (f i)) (fun i => p (f i)) j

theorem Balloting.pull (h : Balloting e a p) (hf : Refines e g f) :
    Balloting g (fun i => a (f i)) (fun i => p (f i)) :=
  ⟨h.toGameBoard.pull hf,fun hg => h.ballot (hf.trans hg)⟩

theorem Balloting.run (h : Balloting e a p) :
    Writes e (fun i => gameLen (p i)) (fun i => gameLog (p i) (p i).rounds)
      (fun i => surveyWork (a i)) (fun i => 8*(a i).W) := by
  refine (Writes.iterate (r:=fun i => gameLog (p i)) h.length h.empty
    (τ:=fun i _ => issueWork (a i) 32) (b:=fun _ => 0) ?_ ?_).atTime 8 ?_
  · intro i; have := h.logSpace i; have := Wp (a i); dsimp; omega
  · intro J g f j hf hj hi hm
    exact (GameLog.mk hm).tick (h.ballot hf hj hi) hi
  intro i
  rw [total_const]
  have hw := h.logLength i
  have hy := Nat.le_trans (h.roundLimit i) (issue_groups _)
  have hx : issueCount (a i)≤issueWork (a i) 32 :=
    Nat.le_mul_of_pos_right _ (Zpower_pos _ _)
  have ha := Nat.mul_le_mul_left (p i).rounds
    (show issueWork (a i) 32+(gameLen (p i)+gameLen (p i))≤5*issueWork (a i) 32 by omega)
  rw [Nat.mul_left_comm] at ha
  have := Nat.le_trans (Nat.mul_le_mul_right _ (h.roundLimit i))
    (issue_rounds (a i) (by decide : 32≤62))
  have := issue_le (a i) (by decide : 32≤62)
  omega

theorem Balloting.save (h : Balloting e a p)
    (hm : ∀ i, n i≤surveyWork (a i)) (hs : ∀ i, 16*(a i).W+s i≤k i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I}, Refines e g f →
      GameLog g (fun i => p (f i)) (fun i => (p (f i)).rounds) →
      Writes g (fun i => n (f i)) (fun i => v (f i)) (fun i => surveyWork (a (f i)))
        (fun i => s (f i))) :
    Writes e n v (fun i => surveyWork (a i)) k := by
  refine h.run.usingTable ?_ ?_ h.logTime hm (fun hf hb => run hf ⟨hb⟩)
  · intro i; have := hs i; have := h.logSpace i; omega
  intro i; have := hs i; have := h.logSpace i; have := Wp (a i); omega

end RangeMode.AG
