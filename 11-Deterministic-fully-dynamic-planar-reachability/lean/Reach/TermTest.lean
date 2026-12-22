module
public import Reach.TermCombine

@[expose] public section

/-! Compilation for both outcomes of comparison and the two rules for feedback loops. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}

theorem sim_yes (l : a ≤ b) (p : Sim w d x t y) :
    Sim w (.cond d h) (test a b x) (t+1) y := by
  intro s lo i M g v f k r m
  simp only [Term.width] at k
  obtain ⟨A,u,pa,a₁,b₁,x₁⟩ := test_action g f (by omega) m
  obtain ⟨N,q,pn,y₁⟩ := p u.ok (u.safe v) f (by omega) (by omega) x₁
  obtain ⟨j,t₁,c⟩ := q.budget
  have e : Act w s lo i (.cond (i+1) (i+2) (d.block i) (h.block i)) A N (10*t+2) :=
    ⟨q.ok,q.frame,_,.yes (g.slot (by omega)) (g.slot (by omega)) (by rwa [a₁,b₁]) t₁,by omega⟩
  exact ⟨N,(u.chain e).weaken (by omega),by omega,y₁⟩

theorem sim_no (l : ¬a ≤ b) (p : Sim w h x t y) :
    Sim w (.cond d h) (test a b x) (t+1) y := by
  intro s lo i M g v f k r m
  simp only [Term.width] at k
  obtain ⟨A,u,pa,a₁,b₁,x₁⟩ := test_action g f (by omega) m
  obtain ⟨N,q,pn,y₁⟩ := p u.ok (u.safe v) f (by omega) (by omega) x₁
  obtain ⟨j,t₁,c⟩ := q.budget
  have e : Act w s lo i (.cond (i+1) (i+2) (d.block i) (h.block i)) A N (10*t+1) :=
    ⟨q.ok,q.frame,_,.no (g.slot (by omega)) (g.slot (by omega)) (by rwa [a₁,b₁]) t₁,by omega⟩
  exact ⟨N,(u.chain e).weaken (by omega),by omega,y₁⟩

theorem sim_stop (p : Sim w d x t (test a b y)) (l : a ≤ b) :
    Sim w (.repeat d) x (t+1) y := by
  intro s lo i M g v f k r m
  simp only [Term.width] at k
  obtain ⟨A,u,pa,t₁⟩ := p g v f (by omega) (by omega) m
  obtain ⟨N,q,pn,a₁,b₁,y₁⟩ := test_action u.ok f (by omega) t₁
  obtain ⟨j,ex,c⟩ := (u.chain q).budget
  exact ⟨N,⟨q.ok,(u.chain q).frame,_,.stop ex (g.slot (by omega)) (g.slot (by omega))
    (by rw [a₁,b₁]; exact l),by omega⟩,by omega,y₁⟩

theorem sim_again (p : Sim w d x t (test a b y)) (l : ¬a ≤ b) (q : Sim w (.repeat d) y u z) :
    Sim w (.repeat d) x (t+u+1) z := by
  intro s lo i M g v f k r m
  have save := k
  simp only [Term.width] at k
  obtain ⟨A,c,pa,t₁⟩ := p g v f (by omega) (by omega) m
  obtain ⟨B,z₁,pb,a₁,b₁,y₁⟩ := test_action c.ok f (by omega) t₁
  have e := c.chain z₁
  obtain ⟨N,d₀,pn,n₀⟩ := q e.ok (e.safe v) f save (by omega) y₁
  obtain ⟨j,ex,u₁⟩ := e.budget
  obtain ⟨j',ex',u₂⟩ := d₀.budget
  exact ⟨N,⟨d₀.ok,e.frame.seq d₀.frame,_,.again ex (g.slot (by omega)) (g.slot (by omega))
    (by rw [a₁,b₁]; exact l) ex',by omega⟩,by omega,n₀⟩

theorem simulate (p : Eval (2^w) d x t y) : Sim w d x t y := by
  induction p with
  | pass => exact sim_pass
  | lit l => exact sim_lit l
  | fst => exact sim_fst
  | snd => exact sim_snd
  | math l h => exact sim_math l h
  | seq _ _ a b => exact sim_seq a b
  | both _ _ a b => exact sim_both a b
  | yes t _ a => exact sim_yes t a
  | no t _ a => exact sim_no t a
  | stop _ t a => exact sim_stop a t
  | again _ t _ a b => exact sim_again a t b

end Reach.Word
