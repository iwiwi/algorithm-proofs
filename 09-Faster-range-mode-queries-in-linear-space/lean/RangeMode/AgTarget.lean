module

public import RangeMode.AgVoting

@[expose] public section

namespace RangeMode.AG
open RAM Machine Cross.Wide

/-- The precise scale at the linear-space point, with natural subtractions. -/
def parameter (n : Nat) : Nat :=
  let L := n.log2+1
  let r := (L / factorW Bulk.standard 1).log2
  let v := r-(r.log2+1)
  2^((L-r-(v+2*r))/2)

def Above (n : Nat) : Prop := cutoffW Bulk.standard 1 ≤ n.log2+1

def Rate (C n k : Nat) : Prop :=
  let L := n.log2+1
  k^2*L^4 ≤ C*n*(L.log2+1)

def FastPreparation (C e n t : Nat) : Prop :=
  t^(2*e) ≤ C*n^(3*e-1)

def Answers (ask : Program) (C : Nat) (A : List Nat) (pre : State) (l z : Nat) : Prop :=
  let n := A.length
  let w := words 20 n
  let initQ := startQuery pre n l z
  ∃ t out, Finishes ask w initQ t out ∧
    Within (pre.reg 0 + C*parameter n) ask w initQ t ∧
    (∀ j≤t, ∀ i<pre.reg 0, (run ask w initQ j).mem i = pre.mem i) ∧
    Exact A l z (out.reg 0) ∧ t≤C*parameter n ∧ Rate C n t

def Builds (build ask : Program) (C : Nat)
    (time : Nat → Nat → Prop) (A : List Nat) : Prop :=
  let n := A.length
  let w := words 20 n
  ∃ t pre, Finishes build w (startPre A) t pre ∧
    Within (C*n) build w (startPre A) t ∧
    pre.reg 0+1 ≤ C*n ∧ t*parameter n ≤ C*n^2 ∧ time n t ∧
    ∀ l z, l<z → z≤n → Answers ask C A pre l z

/-- The cutoff-qualified RAM theorem on the linear-space schedule.
For the simpler preparation set time to the constantly true predicate. -/
def Contract (large : Nat → Prop) (build ask : Program) (C : Nat)
    (time : Nat → Nat → Prop) : Prop :=
  ∀ A : List Nat, 0<A.length → large A.length →
    (∀ x ∈ A, x<2^words 20 A.length) → Builds build ask C time A

def Simple (large : Nat → Prop) : Prop :=
  ∃ build ask C, 0<C ∧ Contract large build ask C (fun _ _ => True)

def Accelerated (large : Nat → Prop) : Prop :=
  ∃ build ask C e, 0<C ∧ 0<e ∧ Contract large build ask C (FastPreparation C e)

/-- Full goal for the linear-space column. The cutoff only changes which
construction runs. All arrays of admissible words have to be handled. -/
def Target : Prop := Accelerated (fun _ => True)

theorem weaker {P : Nat → Prop} (h : Accelerated P) : Simple P := by
  obtain ⟨build,ask,C,e,hC,_,h⟩ := h
  refine ⟨build,ask,C,hC,?_⟩
  intro A hn hP hA
  obtain ⟨t,pre,hf,hw,hs,ht,_,hq⟩ := h A hn hP hA
  exact ⟨t,pre,hf,hw,hs,ht,trivial,hq⟩

theorem scale {A : List Nat} {a : Band.Params}
    (h : Fine.Linked Bulk.standard A.length a) : a.B = parameter A.length :=
  h.clock.formula

theorem repeated {ask : Program} {C : Nat} {A : List Nat} {pre : State}
    (h : ∀ l z, l<z → z≤A.length → Answers ask C A pre l z)
    (qs : List (Nat × Nat)) (hq : ∀ p ∈ qs, p.1<p.2 ∧ p.2≤A.length) :
    ∀ p ∈ qs, Answers ask C A pre p.1 p.2 :=
  fun p hp => h _ _ (hq p hp).1 (hq p hp).2

end RangeMode.AG
