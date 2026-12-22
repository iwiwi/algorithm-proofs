module
public import Reach.HeapBudget

@[expose] public section

/-! Every legal command produces the next invariant under the one compiled code, with exact credit or a release of the accumulated credit. -/
namespace Reach.Routine
open Word Model
variable {w s n t u i j k c a b p r D : Nat} {M N : Mem} {x y : Data} {d h : Term}
variable {o : Op n} {G : Graph n} {L : List (Fin n × Fin n)}
variable {I : Graph n → Nat → Data → Prop}

theorem Rules.initialized (z : Rules d h n c p r I) (q : FrameOK w D n c p r)
    (l : Limit D d h) (u : L.Nodup) (f : planar (inputGraph L)) :
    5+2*L.length ≤ span D n c p r ∧
    ∃ t M, Run (Word.init D d).code w (span D n c p r) 0 (input L) t M ∧
      t+5+2*L.length ≤ 400*epoch n c p r ∧ Inv w D n c p r I (inputGraph L) M 0 := by
  obtain ⟨j,x,e,m,s⟩ := z.launch L u f
  have b := q.size _ u f
  obtain ⟨r₀,r₁,r₂⟩ := q.raw b m
  obtain ⟨a,y⟩ := q.initTime b m
  obtain ⟨N,A,g,k⟩ := init_run l.cold L (e.widen q.word) (Nat.lt_of_le_of_lt r₁ r₂) q.width r₀
  obtain ⟨t,B,w₁⟩ := A.compile
  exact ⟨a,t,N,B,by omega,0,x,q.pos.1,s,g,by simpa [limit] using Nat.le_trans k r₁,
    by simp [charge]⟩

def Outcome (w D n c p r : Nat) (I : Graph n → Nat → Data → Prop) (d h : Term)
    (G : Graph n) (M : Mem) (credit : Nat) (o : Op n) :=
  ∃ t M' next, Run (online D d h).code w (span D n c p r) 0 (command M o) t M' ∧
    t+4+next ≤ credit + allowance n c r ∧ (o.kind = .ask → t+4 ≤ allowance n c r ∧ next ≤ credit) ∧
    Model.answer G o (M' 0) ∧ Inv w D n c p r I (after G o) M' next

theorem Rules.transition (z : Rules d h n c p r I) (q : FrameOK w D n c p r)
    (l : Limit D d h) (m : Inv w D n c p r I G M j) (u : planar G) (f : planar (after G o)) :
    Outcome w D n c p r I d h G M j o := by
  obtain ⟨i,x,v,e,s,b,rfl⟩ := m
  cases z.advance G i x o u v e f with
  | ask tag bit y t k eval small ans =>
    obtain ⟨space,_,bill⟩ := q.warm v b small
    obtain ⟨N,A,g,a,n₀⟩ := l.ask s k (eval.widen q.word) space
    obtain ⟨_,B,z₀⟩ := A.compile
    have pos := q.pos
    have z₁ : after G o = G := by rw [after,k]
    have time : 10*t+30+1+4 ≤ allowance n c r := by unfold allowance; omega
    refine ⟨_,N,charge n c r i,B,by omega,fun _ => ⟨by omega,Nat.le_refl _⟩,?_,?_⟩
    · rwa [n₀]
    rw [z₁]; exact ⟨i,x,v,e,g,by omega,rfl⟩
  | edit word y t k w₁ eval small next =>
    obtain ⟨space,new,bill⟩ := q.warm v b small
    obtain ⟨N,A,g,a⟩ := l.patch s k (eval.widen q.word) space
    obtain ⟨_,B,z₀⟩ := A.compile
    exact ⟨_,N,charge n c r (i+1),B,by omega,fun u => (k u).elim,fun u => (k u).elim,
      i+1,y,w₁,next,g,Nat.le_trans a new,rfl⟩
  | reset word L t k full eval work nodup eq =>
    have ok : planar (inputGraph L) := by rwa [eq]
    obtain ⟨a,y,boot,m,h₁⟩ := z.launch L nodup ok
    have size := q.size _ nodup ok
    obtain ⟨p₀,p₁,p₂⟩ := q.raw size m
    have need := (q.need v).2
    obtain ⟨N,A,g,u₁⟩ := l.reset s k (eval.widen q.word) (by omega) (boot.widen q.word)
      (by rw [raw_length]; omega) (by rw [raw_length]; exact p₀)
    rw [raw_length] at A u₁
    obtain ⟨_,B,z₀⟩ := A.compile
    have bill := q.resetTime full size work m
    rw [eq] at h₁
    exact ⟨_,N,0,B,by omega,fun y => (k y).elim,fun y => (k y).elim,0,y,q.pos.1,h₁,g,
      by simpa [limit] using Nat.le_trans u₁ p₁,by simp [charge]⟩

end Reach.Routine
