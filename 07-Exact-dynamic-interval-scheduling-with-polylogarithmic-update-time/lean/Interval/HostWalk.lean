module

public import Interval.HostStep

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Host

open Storage (after after_add)

variable {x y z : Config τ .finished} {i j : Nat} {P : Config τ .finished → Prop}
  {a : Port} {cmd : Instr τ a} {v : Payload τ a} {n h : Nat}

structure Each (P : Config τ .finished → Prop) (x y : Config τ .finished) (n : Nat) : Prop where
  endAt : after x n = y
  step : ∀ i, i < n → P (after x i)

theorem Each.one (p : P x) : Each P x (next (program τ) x) 1 := by
  refine ⟨rfl,?_⟩
  intro i lt
  subst_vars
  rw [show i = 0 by omega]
  exact p

theorem Each.add (r : Each P x y i) (s : Each P y z j) :
    Each P x z (i+j) := by
  refine ⟨by rw [after_add,r.endAt,s.endAt],?_⟩
  intro k lt
  by_cases e : k < i
  · exact r.step k e
  · rw [show k = i+(k-i) by omega,after_add,r.endAt]
    exact s.step _ (by omega)

theorem chain (r : Trip (program τ) cmd v n h) (inbound : Safe cmd)
    (s : Stack τ .finished a) (outbound : Counts (.live (.ret v) s)) :
    Each Counts (.live cmd s) (delivered (program τ) v s) n := by
  induction r with
  | ret => exact .one outbound
  | @go a q v n h _ ih =>
    have p := dispatch_ok q inbound
    exact (Each.one (enter q inbound s)).add (ih p.nextSafe s outbound)
  | @push a d q k v u n h m g sub _ il ir =>
    obtain ⟨ok,good⟩ := inbound
    have result := good v n h sub
    have first := il ok (.more k s) (leave k v result s)
    have second := ir (resume_ok k v result).nextSafe s outbound
    exact ((Each.one (callSite q k s)).add first).add second

def made (x : Config τ .finished) : Nat → Nat
  | 0 => 0
  | j+1 => made x j + fresh (after x j)

def cleared (x : Config τ .finished) : Nat → Nat
  | 0 => 0
  | j+1 => cleared x j + release (after x j)

structure Census (x : Config τ .finished) (n : Nat) : Prop where
  live : (total x).live+made x n = (total (after x n)).live+cleared x n
  pending : (total (after x n)).due+cleared x n ≤ (total x).due
  newCount : made x n ≤ n
  oldCount : cleared x n ≤ n

theorem census (run : Each Counts x y n) (le : i ≤ n) : Census x i := by
  induction i with
  | zero => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | succ i ih =>
    obtain ⟨a,b,c,d⟩ := ih (by omega)
    obtain ⟨e,f,g,h⟩ := run.step i le
    rw [show next (program τ) (after x i) = after x (i+1) from rfl] at e f
    constructor <;> simp (config := {failIfUnchanged := false}) only [made,cleared] <;> omega

theorem made_mono (x : Config τ .finished) (le : i ≤ j) : made x i ≤ made x j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [made]; omega

end Host
end Engine
end Interval.Live
