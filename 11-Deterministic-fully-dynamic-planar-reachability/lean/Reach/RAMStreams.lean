module
public import Reach.RAMSafety

@[expose] public section

/-! The trace is a mathematical record of completed instructions. It is never supplied to the data structure or stored by it. -/
namespace Reach.Model
variable {n t u i j a b w s k : Nat} {M N Q : Mem} {p : Code}
  {G : Graph n} {o : Op n} {L : List (Fin n × Fin n)}

abbrev Records := List (Nat × Mem)

def admissible (G : Graph n) : List (Op n) → Prop
  | [] => True
  | o::l => planar (after G o) ∧ admissible (after G o) l

def execute (p : Code) (w s : Nat) : Mem → List (Op n) → Records → Prop
  | _,[],[] => True
  | M,o::l,(t,N)::r => Run p w s 0 (command M o) t N ∧ execute p w s N l r
  | _,_,_ => False

def accurate (w s allot : Nat) : Graph n → List (Op n) → Records → Prop
  | _,[],[] => True
  | G,o::l,(t,N)::r => InSpace w s N ∧ answer G o (N 0) ∧
      (o.kind = .ask → t+4 ≤ allot) ∧ accurate w s allot (after G o) l r
  | _,_,_ => False

def writes : List (Op n) → Nat
  | [] => 0
  | o::l => if o.kind = .ask then writes l else writes l+1

def writingTime : List (Op n) → Records → Nat
  | o::l,(t,_)::r => if o.kind = .ask then writingTime l r else t+4+writingTime l r
  | _,_ => 0

variable {l : List (Op n)} {r u' : Records}

theorem unique_trace (v : execute p w s M l r) (e : execute p w s M l u') :
    r = u' := by
  induction l generalizing M r u' with
  | nil => cases r <;> cases u' <;> simp_all [execute]
  | cons o l ih =>
    cases r with
    | nil => exact False.elim v
    | cons a r =>
      cases u' with
      | nil => exact False.elim e
      | cons b u =>
        obtain ⟨i,N⟩ := a
        obtain ⟨j,Q⟩ := b
        rw [execute] at v e
        obtain ⟨rfl,rfl⟩ := v.1.unique e.1
        rw [ih v.2 e.2]

def allTime (r : Records) := (r.map (fun z => z.1+4)).sum

theorem total_trace (v : accurate w s k G l r) :
    allTime r + k*writes l ≤ k*l.length + writingTime l r := by
  induction l generalizing G r with
  | nil =>
    cases r
    · simp [allTime,writes]
    exact False.elim v
  | cons o l ih =>
    cases r with
    | nil => exact False.elim v
    | cons a r =>
      obtain ⟨t,N⟩ := a
      rw [accurate] at v
      have z := ih v.2.2.2
      have d : allTime ((t,N)::r) = t+4+allTime r := by simp [allTime]
      rw [d,List.length_cons,writes,writingTime,Nat.mul_succ]
      by_cases e : o.kind = .ask
      · rw [ite_eq_left e,ite_eq_left e]
        have := v.2.2.1 e
        omega
      rw [ite_eq_right e,ite_eq_right e,Nat.mul_succ]
      omega

end Reach.Model
