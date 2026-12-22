module
public import Reach.RAMAccount

@[expose] public section

/-! Sequence form of the uniform theorem and its explicit comparison to the balanced online exponent. -/
namespace Reach.Model
variable {n t u i j a b w s k : Nat} {M N Q : Mem} {p : Code}
  {G : Graph n} {o : Op n} {L : List (Fin n × Fin n)}

def OnlineTraces (a b : Nat) : Prop :=
  0 < b ∧ ∃ (init step : Code) (C d : Nat), 0 < C ∧
  ∀ n : Nat, ∃ (s time : Nat),
    let w := C * logScale n
    5 + n ≤ s ∧ s ≤ 2^w ∧ bound n 1 1 C d s ∧ bound n a b C d time ∧
    ∀ L : List (Fin n × Fin n), L.Nodup → planar (inputGraph L) →
      5 + 2*L.length ≤ s ∧
      (∃ t M, Run init w s 0 (input L) t M) ∧
      ∀ t M, Run init w s 0 (input L) t M →
        InSpace w s M ∧ bound n 1 1 C d (t + 5 + 2*L.length) ∧
        ∀ l, admissible (inputGraph L) l → correct_trace step w s time (inputGraph L) M l

theorem OnlineAmortized.traces (q : OnlineAmortized a b) : OnlineTraces a b := by
  obtain ⟨b0,init,step,C,d,c,u⟩ := q
  refine ⟨b0,init,step,C,d,c,fun n => ?_⟩
  obtain ⟨s,I,time,m,v,f,z,t,h⟩ := u n
  refine ⟨s,time,m,v,f,z,fun L nd g => ?_⟩
  obtain ⟨l,r,M,e,k,j⟩ := t L nd g
  refine ⟨l,⟨_,_,e⟩,fun i N a => ?_⟩
  obtain ⟨rfl,rfl⟩ := e.unique a
  have x := e.preserves (input_fits m v l)
  exact ⟨x,k,fun _ => rule.correct h m v g j x⟩

theorem verified_sequences : OnlineTraces 5 8 := Poll.online.traces

theorem verified_exponent : ∃ a b, 110*a < 73*b ∧ 125*a < 83*b ∧ OnlineAmortized a b :=
  ⟨5,8,by decide,by decide,Poll.online⟩

end Reach.Model
