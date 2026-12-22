module
public import Reach.Target

@[expose] public section

/-! A deterministic three-round word-cell probe model. Previous observations and the command are the only arguments available to each decision. No inter-command private state. Computation within one call is uncharged. -/
namespace Reach.Probe
open Model
variable {n w s b : Nat} {M N : Mem} {o : Op n}

abbrev Writes := List (Nat × Nat)

def scatter (M : Mem) : Writes → Mem
  | [] => M
  | (i,v)::r => scatter (put M i v) r

def legalRead (s : Nat) (I : List Nat) := ∀ i ∈ I, i < s
def legalWrite (b s : Nat) (W : Writes) := ∀ z ∈ W, z.1 < s ∧ z.2 < b

structure Effect where
  bit : Nat
  writes : Writes

structure Program (n : Nat) where
  setup : List (Fin n × Fin n) → Writes
  first : Op n → List Nat
  second : Op n → List Nat → List Nat
  third : Op n → List Nat → List Nat → List Nat
  finish : Op n → List Nat → List Nat → List Nat → Effect

def blank : Mem := fun _ => 0

def Init (p : Program n) (b s : Nat) (L : List (Fin n × Fin n)) (cost : Nat) (M : Mem) :=
  legalWrite b s (p.setup L) ∧ M = scatter blank (p.setup L) ∧
    cost = 5 + 2*L.length + (p.setup L).length

def Run (p : Program n) (b s : Nat) (M : Mem) (o : Op n)
    (cost bit : Nat) (N : Mem) :=
  let I := p.first o
  let a := I.map M
  let J := p.second o a
  let d := J.map M
  let K := p.third o a d
  let g := p.finish o a d (K.map M)
  legalRead s I ∧ legalRead s J ∧ legalRead s K ∧ legalWrite b s g.writes ∧
    N = scatter M g.writes ∧ bit = g.bit ∧ bit < b ∧
    cost = 4 + I.length + J.length + K.length + g.writes.length

/-- Nonuniform deterministic cell probes. The program depends on n alone.
The bit bound also covers the input length, command, endpoints and addresses. -/
def Online (a d : Nat) : Prop :=
  0 < d ∧ ∃ C k : Nat, 0 < C ∧ ∀ n : Nat,
    ∃ (p : Program n) (s time : Nat) (Inv : Graph n → Mem → Nat → Prop),
      let b := 2^(C*logScale n)
      n+4 ≤ b ∧ s ≤ b ∧ bound n 1 1 C k s ∧ bound n a d C k time ∧
      (∀ L, L.Nodup → planar (inputGraph L) →
        5+2*L.length ≤ b ∧ ∃ t M, Init p b s L t M ∧ bound n 1 1 C k t ∧ Inv (inputGraph L) M 0) ∧
      (∀ (G : Graph n) M credit (o : Op n), planar G → Inv G M credit → planar (after G o) →
        ∃ t bit N next, Run p b s M o t bit N ∧ t+next ≤ credit+time ∧
          (o.kind = .ask → t ≤ time ∧ next ≤ credit) ∧
          Model.answer G o bit ∧ Inv (after G o) N next)

def Root := Online 1 2

theorem scatter_value {W : Writes} {a v : Nat}
    (set : ∀ x, (a,x) ∈ W → x = v) (init : M a = v ∨ (a,v) ∈ W) :
    scatter M W a = v := by
  induction W generalizing M with
  | nil => exact init.resolve_right (by simp)
  | cons z W ih =>
    rcases z with ⟨i,u⟩
    rw [scatter]
    apply ih (fun x h => set _ (.tail _ h))
    by_cases t : i = a
    · subst i
      exact .inl (by simp [put,set u (.head _)])
    rcases init with h|h
    · exact .inl (by simp [put,Ne.symm t,h])
    exact .inr ((List.mem_cons.mp h).resolve_left (fun e => t (congrArg Prod.fst e.symm)))

theorem scatter_bounded {W : Writes} (h : legalWrite b s W) (m : ∀ i, M i < b) :
    ∀ i, scatter M W i < b := by
  induction W generalizing M with
  | nil => exact m
  | cons z W ih =>
    rcases z with ⟨i,u⟩
    rw [scatter]
    apply ih (fun _ t => h _ (.tail _ t))
    intro j
    unfold put
    split
    · exact (h _ (.head _)).2
    exact m j

end Reach.Probe
