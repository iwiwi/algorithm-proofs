module
public import Reach.RAMStreams

@[expose] public section

/-! Discharge the potential over the edits alone. Queries cannot increase the amount available to a later edit and must each pay their actual cost. -/
namespace Reach.Model
variable {n t u i j a b w s k : Nat} {M N Q : Mem} {p : Code}
  {G : Graph n} {o : Op n} {L : List (Fin n × Fin n)}

def rule (p : Code) (w s k : Nat) (Inv : Graph n → Mem → Nat → Prop) :=
  ∀ (G : Graph n) M credit (o : Op n), planar G → Inv G M credit → planar (after G o) →
    ∃ t M' next, Run p w s 0 (command M o) t M' ∧
      t+4+next ≤ credit+k ∧ (o.kind = .ask → t+4 ≤ k ∧ next ≤ credit) ∧
      answer G o (M' 0) ∧ Inv (after G o) M' next

variable {Inv : Graph n → Mem → Nat → Prop} {l : List (Op n)} {r : Records} {credit : Nat}

theorem account (d : rule p w s k Inv) (m : 5+n ≤ s) (c : s ≤ 2^w)
    (h : planar G) (v : Inv G M credit) (z : InSpace w s M) (a : admissible G l) :
    ∃ r, execute p w s M l r ∧ accurate w s k G l r ∧
      writingTime l r ≤ credit + k*writes l := by
  induction l generalizing G M credit with
  | nil => exact ⟨[],trivial,trivial,Nat.zero_le _⟩
  | cons o l ih =>
    rw [admissible] at a
    obtain ⟨t,N,next,f,u,j,q,x⟩ := d G M credit o h v a.1
    have y := f.preserves (z.command m c o)
    obtain ⟨r,e,g,b⟩ := ih a.1 x y a.2
    refine ⟨(t,N)::r,⟨f,e⟩,⟨y,q,fun t => (j t).1,g⟩,?_⟩
    rw [writingTime,writes]
    split
    · rename_i eq; have := (j eq).2; omega
    rw [Nat.mul_succ]; omega

def correct_trace (p : Code) (w s k : Nat) (G : Graph n) (M : Mem) (l : List (Op n)) :=
  (∃ r, execute p w s M l r) ∧
    ∀ r, execute p w s M l r →
    accurate w s k G l r ∧ writingTime l r ≤ k*writes l ∧ allTime r ≤ k*l.length

theorem rule.correct (d : rule p w s k Inv) (m : 5+n ≤ s) (c : s ≤ 2^w)
    (h : planar G) (v : Inv G M 0) (z : InSpace w s M) (a : admissible G l) :
    correct_trace p w s k G M l := by
  obtain ⟨r,e,g,b⟩ := account d m c h v z a
  refine ⟨⟨r,e⟩,?_⟩
  intro r' t
  obtain rfl := unique_trace e t
  have := total_trace g
  exact ⟨g,by omega,by omega⟩

end Reach.Model
