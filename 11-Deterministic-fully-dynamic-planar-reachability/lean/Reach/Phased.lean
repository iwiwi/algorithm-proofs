module
public import Reach.InstructionStep

@[expose] public section

/-! A reduction for periodic algorithms. The specification requires actual evaluation by two fixed terms on every admissible instance. -/
namespace Reach.Routine
open Word Model
variable {w s n t u i j k c a b p r D : Nat} {M N : Mem} {x y : Data} {d h : Term}
variable {o : Op n} {G : Graph n} {L : List (Fin n × Fin n)}

def records (n : Nat) :=
  ∀ L : List (Fin n × Fin n), L.Nodup → planar (inputGraph L) → L.length ≤ 7*n

structure Scale (a b : Nat) (P R : Nat → Nat) (k : Nat) : Prop where
  den : 0 < b
  enough : ∀ n, n+2 ≤ P n * R n
  linear : ∀ n, P n * R n ≤ Alg.factor n k * (n+2)
  power : ∀ n, R n ^ b ≤ Alg.factor n k ^ b * (n+2)^a

def tick (n c r : Nat) := Alg.factor n c * r
def epoch (n c p r : Nat) := p * tick n c r

def Launch (d : Term) (n c p r : Nat) (I : Graph n → Nat → Data → Prop) :=
  ∀ L : List (Fin n × Fin n), L.Nodup → planar (inputGraph L) →
  ∃ t x, Eval (Alg.words n c) d (graph n (raw L)) t x ∧ t ≤ epoch n c p r ∧ I (inputGraph L) 0 x

inductive Response (h : Term) (n c p r : Nat) (I : Graph n → Nat → Data → Prop)
    (G : Graph n) (i : Nat) (x : Data) (o : Op n) : Prop
  | ask (tag bit : Nat) (y : Data) (t : Nat) : o.kind = .ask →
      Eval (Alg.words n c) h (request x o) t (test tag bit y) → t ≤ tick n c r →
      Model.answer G o bit → Response h n c p r I G i x o
  | edit (b : Nat) (y : Data) (t : Nat) : o.kind ≠ .ask → i+1 < p →
      Eval (Alg.words n c) h (request x o) t (test 0 b y) → t ≤ tick n c r →
      I (after G o) (i+1) y → Response h n c p r I G i x o
  | reset (b : Nat) (L : List (Fin n × Fin n)) (t : Nat) : o.kind ≠ .ask → i+1 = p →
      Eval (Alg.words n c) h (request x o) t (test 1 b (Alg.put (raw L))) → t ≤ epoch n c p r →
      L.Nodup → inputGraph L = after G o → Response h n c p r I G i x o

structure Rules (d h : Term) (n c p r : Nat) (I : Graph n → Nat → Data → Prop) : Prop where
  launch : Launch d n c p r I
  advance : ∀ G i x o, planar G → i < p → I G i x → planar (after G o) →
    Response h n c p r I G i x o

def Periodic (a b : Nat) : Prop :=
  ∃ (P R : Nat → Nat) (k c : Nat) (d h : Term), Scale a b P R k ∧
    ∀ n, ∃ I, Rules d h n c (P n) (R n) I

def top (D n c p r : Nat) := floorAt D n + 64*epoch n c p r
def span (D n c p r : Nat) := top D n c p r + 16*epoch n c p r
def limit (D n c p r i : Nat) := top D n c p r + i*(8*tick n c r)

def charge (n c r i : Nat) := i*(400*tick n c r)
def allowance (n c r : Nat) := 450*tick n c r

def Inv (w D n c p r : Nat) (I : Graph n → Nat → Data → Prop)
    (G : Graph n) (M : Mem) (credit : Nat) :=
  ∃ i x, i < p ∧ I G i x ∧ Live w (span D n c p r) D n M x ∧
    M ptr ≤ limit D n c p r i ∧ credit = charge n c r i

structure FrameOK (w D n c p r : Nat) : Prop where
  period : n+2 ≤ p*r
  lower : 13 ≤ D
  width : span D n c p r ≤ 2^w
  word : Alg.words n c ≤ 2^w
  size : records n

end Reach.Routine
