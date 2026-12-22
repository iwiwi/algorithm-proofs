module
public import Reach.Problem
public import Reach.ReplayStream

@[expose] public section

/-! Audit of regression observables. The native algorithm and a pair of
fixed finite RAM programs have the same visible response at every
position. The address and time bounds apply to the RAM execution only. -/
namespace TraceCheck
open Reach Model Process

variable {n w s T : Nat} {G : Graph n} {o : Op n} {m : Mem}
  {l : List (Op n)} {r : Records} {bs : List (Option Bool)} {b : Option Bool}

def observe (o : Op n) (m : Mem) : Option Bool :=
  if o.kind = .ask then some (decide (m 0 = 1)) else none

def stream : List (Op n) → Records → List (Option Bool)
  | o::q,(_,m)::t => observe o m :: stream q t
  | _,_ => []

theorem one (a : answer G o (m 0)) (e : Replay.reports G o b) :
    observe o m = b := by
  unfold Replay.reports at e
  unfold observe
  split
  · rename_i h
    rw [ite_eq_left h] at e
    obtain ⟨v,rfl,z⟩ := e
    have t := (a h).2.trans z.symm
    simp only [t]
    cases v <;> rfl
  rename_i h
  rw [ite_eq_right h] at e
  exact e.symm

theorem all (a : accurate w s T G l r) (e : Replay.matchesAll G l bs) :
    stream l r = bs := by
  induction l generalizing G r bs with
  | nil =>
    cases bs
    · cases r <;> rfl
    exact False.elim e
  | cons o l ih =>
    cases r with
    | nil => exact False.elim a
    | cons z r =>
      cases bs with
      | nil => exact False.elim e
      | cons b bs =>
        obtain ⟨t,m⟩ := z
        rw [accurate] at a
        rw [Replay.matchesAll] at e
        rw [stream,one a.2.1 e.1,ih a.2.2.2 e.2]

/-- All RAM answers agree with the Lean function called by the
reference driver. No RAM record is supplied to the evaluator. -/
theorem same_stream :
    ∃ (init step : Code) (C d : Nat), 0 < C ∧
      ∀ n : Nat, ∃ s T : Nat,
        let w := C * logScale n
        let K := C * logScale n ^ d
        5+n ≤ s ∧ s ≤ 2^w ∧ s ≤ K*(n+2) ∧ T^8 ≤ K^8*(n+2)^5 ∧
        ∀ E : List (Fin n × Fin n), E.Nodup → Pairs.Surface (inputGraph E) →
          5+2*E.length ≤ s ∧
          (∃ t M, Run init w s 0 (input E) t M) ∧
          ∀ t M, Run init w s 0 (input E) t M →
            InSpace w s M ∧ t+5+2*E.length ≤ K*(n+2) ∧
            ∀ l, legalMaps (inputGraph E) l →
              (∃ r, execute step w s M l r) ∧
              ∀ r, execute step w s M l r →
                accurate w s T (inputGraph E) l r ∧
                writingTime l r ≤ T * writes l ∧ allTime r ≤ T * l.length ∧
                stream l r = Replay.runCommands (Replay.init n (Word.raw E)) (l.map showOp) := by
  obtain ⟨init,step,C,d,pos,h⟩ := verified_planar
  refine ⟨init,step,C,d,pos,fun n => ?_⟩
  obtain ⟨s,T,u,v,f,g,t⟩ := h n
  refine ⟨s,T,u,v,f,g,fun E nd p => ?_⟩
  obtain ⟨a,b,c⟩ := t E nd p
  refine ⟨a,b,fun i M x => ?_⟩
  obtain ⟨z,k,j⟩ := c i M x
  refine ⟨z,k,fun l e => ?_⟩
  obtain ⟨ex,y⟩ := j l e
  refine ⟨ex,fun r op => ?_⟩
  obtain ⟨acc,ed,ttl⟩ := y r op
  exact ⟨acc,ed,ttl,all acc (Replay.native_stream nd
    ((Planarity.planar_iff_surface _).mpr p) l ((legalMaps_iff _ _).mp e))⟩

theorem small_period (h : n < 255) : Poll.period n = 8 := by
  have t : (Alg.digits n).length < 8 := by
    have l := Poll.digits_lower n
    apply Nat.lt_of_not_ge
    intro e
    have z : 256 ≤ 2^(Alg.digits n).length :=
      Nat.pow_le_pow_right (by decide : 0 < 2) e
    omega
  rw [Poll.period,Poll.eighth,Poll.exponent,Nat.div_eq_of_lt t]

theorem threshold : Poll.eighth 255 = 4 ∧ Poll.period 255 = 64 := by
  simp [Poll.period,Poll.eighth,Poll.exponent,Alg.digits]

end TraceCheck

#check TraceCheck.one
#print axioms TraceCheck.one
#check TraceCheck.all
#print axioms TraceCheck.all
#check TraceCheck.same_stream
#print axioms TraceCheck.same_stream
#check TraceCheck.small_period
#print axioms TraceCheck.small_period
#check TraceCheck.threshold
#print axioms TraceCheck.threshold
