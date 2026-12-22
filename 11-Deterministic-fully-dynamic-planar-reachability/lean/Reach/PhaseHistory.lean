module
public import Reach.ReplayLift

@[expose] public section

/-! The online history domain has no future field. At a reset even the emitted graph list has to be computed. -/
namespace Reach.Process
open Word Alg Model Routine
variable {I J X Y : Type} {Γ : Env I} {n k i j a b : Nat} {A U : Arcs} {L R : List Cmd}

structure Source where
  n : Nat
  list : List (Fin n × Fin n)
  distinct : list.Nodup
  legal : planar (inputGraph list)

abbrev Picture (X : Type) := (a : Source) → List (Op a.n) → X

structure Call (P : Nat → Nat) where
  start : Source
  log : List (Op start.n)
  op : Op start.n
  age : log.length < P start.n
  prior : planar (applied start.list log)
  legal : planar (after (applied start.list log) op)

variable {P R : Nat → Nat} [Store X]

def Source.raw (f : Source) := Word.raw f.list

def Call.size (j : Call P) := j.start.n
def Call.cmd (j : Call P) := showOp j.op
def Call.journal (j : Call P) := j.log.map showOp
def Call.ask (j : Call P) := j.op.kind = .ask
def Call.last (j : Call P) := j.log.length+1 = P j.size

def header (P : Nat → Nat) (V : Picture X) (f : Source) (H : List (Op f.n)) :=
  (P f.n - H.length,(f.n,f.raw),H.map showOp,V f H)

def encoded (P : Nat → Nat) (V : Picture X) (f : Source) (H : List (Op f.n)) :=
  Alg.put (header P V f H)

def source (f : Source) := graph f.n f.raw

def args (V : Picture X) (j : Call P) := request (encoded P V j.start j.log) j.op

def Call.answer (j : Call P) :=
  Wave.reach (replay j.start.raw j.journal) j.op.a.val j.op.b.val

def Call.rebuilt (j : Call P) :=
  replay j.start.raw (j.cmd::j.journal)

def Call.updated (j : Call P) (V : Picture X) := encoded P V j.start (j.op::j.log)

def answerBit (x : Bool) := if x then 1 else 0

def reply (V : Picture X) (j : Call P) :=
  if j.op.kind = .ask then test 0 (answerBit j.answer) (.atom 0)
  else if j.log.length+1 = P j.size then test 1 0 (Alg.put j.rebuilt)
  else test 0 0 (j.updated V)

def effort (R : Nat → Nat) (j : Call P) :=
  if j.op.kind = .ask then R j.size
  else if j.log.length+1 = P j.size then P j.size * R j.size
  else R j.size

theorem Call.correct (j : Call P) :
    Model.answer (applied j.start.list j.log) j.op (answerBit j.answer) := by
  intro k
  have e : j.answer = true ↔ Path (applied j.start.list j.log) j.op.a j.op.b := replay_walk ..
  unfold answerBit; rw [←e]
  cases j.answer <;> simp

theorem Call.rebuild (j : Call P) :
    ∃ A : List (Fin j.start.n × Fin j.start.n), j.rebuilt = Word.raw A ∧ A.Nodup ∧
      inputGraph A = after (applied j.start.list j.log) j.op :=
  replay_typed j.start.list (j.op::j.log)

def tracks (P : Nat → Nat) (V : Picture X) (n : Nat) (G : Graph n) (i : Nat) (x : Data) :=
  ∃ (B : List (Fin n × Fin n)) (d : B.Nodup) (l : planar (inputGraph B)) (H : List (Op n)),
    applied B H = G ∧ H.length = i ∧ x = encoded P V ⟨n,B,d,l⟩ H

end Reach.Process
