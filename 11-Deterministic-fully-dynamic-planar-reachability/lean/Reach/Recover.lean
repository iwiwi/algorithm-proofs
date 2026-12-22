module
public import Reach.Roll

@[expose] public section

/-! A controller with a restoration theorem at every step. Both
the hierarchy edit budget and marks refer to centre names. -/
namespace Reach.Patch
open Flux Tape Thirds Cost
variable {V E : Type} {p : Ends V E} {n : Nat} {S : PredV E}
    {initial : Live E} {next : Live E → Operation E → Live E}
    {inv : Live E → Prop}

def Recover (p : Ends V E) (state : Live E) (n : Nat) :=
  ∀ {Y J B : Type} [DecidableEq Y] [DecidableEq J] [DecidableEq B]
    {q : Ends Y J} {d : Ends B J} {r : Dart J → Dart J}
    {U : List Y} {L : List J} {D : List B} {i : Y → V} {j : J → E}
    {u : Point Y J → Nat} {dirty marked : PredV Nat} {old bank : Cache}
    {dir : Signal (Dart J)} {lam beta e k space : Nat},
    Piece p state q i j → Sphere q d L U D → Orders q d r →
    simpleEnds q → (∀ e, e ∈ L) → Cubic q L → U.length ≤ n →
    ∀ tree : VertexTree Y, tree.valid q (localTree state j) →
    tree.set = ones → tree.height+1 ≤ lam*scale n 1 →
    Inject u → (∀ x, u x < space) →
    Consistent old → Budget marked k →
    Welcome q d r L dir u ones space (arena n) old bank marked dirty →
    edits old (tree.display u) + k ≤ beta*scale n e →
    Done tree q d r U L u space n dir bank lam beta e

theorem Phase.recover (run : Phase p S (1+4*radius n) initial next inv)
    {state} (member : inv state) (few : state.additions ≤ radius n) :
    Recover p state n := by
  intro Y J B _ _ _ q d r U L D i j u dirty marked old bank dir lam beta e k space
    z map o ne all sub size tree hierarchy top height inj limit ok mark access ed
  exact restore tree hierarchy top map o ne all sub (z.spans (run.valid _ member))
    inj limit (z.current_width (run.valid _ member) few) size height ok mark access ed

theorem rolling [DecidableEq E] [Inhabited E] (h : Packing p n S) :
    ∃ s next inv, Phase p S (1+4*radius n) s next inv ∧
      ∀ z, inv z → z.additions ≤ radius n → Service p z n ∧ Recover p z n := by
  obtain ⟨s,next,inv,f,k⟩ := phases h
  exact ⟨_,_,_,f,fun z m l => ⟨k z m l,f.recover m l⟩⟩

end Reach.Patch
