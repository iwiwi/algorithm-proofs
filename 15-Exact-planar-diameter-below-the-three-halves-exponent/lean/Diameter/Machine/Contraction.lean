module

public import Diameter.Machine.StoredPasses
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

/-!
# Queries on a stored contraction tree

The index in the mathematical development stores a function. To
bound the full cost of applying that function at an arbitrary depth,
store first-order data at every internal node and evaluate by a
separate traversal. The conversion theorem is an equality of meters.
-/

namespace Diameter.Multiple

inductive PathData (A B : Type)
  | leaf (data : A)
  | fork (table : B) (cut : Nat) (left right : PathData A B)

abbrev Path (V D : Type) := PathData (Positions.Table × Trie Int) (Table V D)

structure Archive (V D : Type) where
  changes : Events V D
  path : Path V D

variable {V D : Type}

def readAt (K : V → Nat) (i : Nat) : Path V D → V → Meter Int
  | .leaf z,x =>
    let y := lookup K z.1 z.2 x
    ⟨y.out.getD 0,y.work+1⟩
  | .fork t j a c,x =>
    let p := see K t x
    let target := match p.out.bind Slot.stem with
      | none => (x,(0:Int))
      | some z => (z.tail,z.cost)
    let v := if i ≤ j then readAt K i a target.1 else readAt K i c target.1
    (⟨v.out+target.2,p.work+v.work+4⟩ : Meter _).add 1

def exposeIndex (K : V → Nat) (a : Archive V D) : Index V D :=
  ⟨a.changes,fun i => readAt K i a.path⟩

def convert (K : V → Nat) (a : Meter (Archive V D)) : Meter (Index V D) :=
  ⟨exposeIndex K a.out,a.work⟩

def fork (t : Table V D) (l j r : Nat) (xs : Rows V D)
    (a c : Archive V D) : Meter (Archive V D) :=
  ⟨⟨emit l r xs ++ (a.changes ++ c.changes),.fork t j a.path c.path⟩,
    2*xs.length+a.changes.length+3⟩

theorem fork_ok (K : V → Nat) (t : Table V D) (l j r : Nat) (xs : Rows V D)
    (a c : Archive V D) :
    convert K (fork t l j r xs a c) =
      join K t l j r xs (exposeIndex K a) (exposeIndex K c) := by
  unfold convert fork join exposeIndex
  simp only [Meter.mk.injEq,Index.mk.injEq,true_and,and_true]
  funext i x
  rw [readAt]
  split <;> rfl

def rawTables (K : V → Nat) (I : Instance V D) (s : V) (k : Nat) :
    Meter (Positions.Table × Trie Int) :=
  let rank := Positions.build K 0 (I.nodes++[s])
  let es := project K rank.out I
  let d := Search.Flat.solve es.out I.nodes.length k
  let t := writeLabels d.out
  ⟨(rank.out,t.out),3*I.nodes.length+4+rank.work+es.work+d.work+t.work⟩

variable [DecidableEq D] [Inhabited V] [Inhabited D]

def endArchive (K : V → Nat) (order : D → Nat) (source : Nat → V)
    (k l : Nat) (I : Instance V D) : Meter (Archive V D) :=
  let a := rawTables K I (source l) k
  let f := finish K order source k l I
  ⟨⟨f.out.changes,.leaf a.out⟩,f.work⟩

omit [DecidableEq D] in
theorem end_ok (K : V → Nat) (order : D → Nat) (source : Nat → V)
    (k l : Nat) (I : Instance V D) :
    convert K (endArchive K order source k l I) = finish K order source k l I := by
  rfl

def create (K : V → Nat) (order ord : D → Nat) (source : Nat → V) (k : Nat) :
    Nat → Nat → Nat → Instance V D → Meter (Archive V D)
  | 0,l,_,I => (endArchive K order source k l I).add 1
  | b+1,l,r,I =>
    if r ≤ l then (endArchive K order source k l I).add 1 else
      let j := (l+r)/2
      let z := pass K order ord source k l r I
      let a := create K order ord source k b l j z.out.next
      let c := create K order ord source k b (j+1) r z.out.next
      (fork z.out.table l j r z.out.rows a.out c.out).add (z.work+a.work+c.work+3)

def prepared (K : V → Nat) (order ord : D → Nat) (source : Nat → V) (k b l r : Nat)
    (I : Instance V D) :=
  convert K (create K order ord source k b l r I)

theorem prepared_ok (K : V → Nat) (order ord : D → Nat) (source : Nat → V) (k b l r : Nat)
    (I : Instance V D) :
    prepared K order ord source k b l r I = assemble K order ord source k b l r I := by
  have add (a : Meter (Archive V D)) (n : Nat) :
      convert K (a.add n) = (convert K a).add n := rfl
  unfold prepared
  induction b generalizing l r I with
  | zero => rw [create,assemble,add,end_ok]
  | succ b ih =>
    rw [create,assemble]
    split
    · rw [add,end_ok]
    simp only [add,fork_ok,←ih]
    rfl

end Diameter.Multiple

namespace Diameter.Multiple.PathData

def encoding (A B : Type) (rA : A → Word → Prop) (rB : B → Word → Prop) : PathData A B → Word → Prop
  | .leaf x0, v =>
    v.left = Word.number 0 ∧
    rA x0 (v.right.atPos 0) ∧ True
  | .fork x0 x1 x2 x3, v =>
    v.left = Word.number 1 ∧
    rB x0 (v.right.atPos 0) ∧
    Shape.nat.atGrade 0 x1 (v.right.atPos 1) ∧
    encoding A B rA rB x2 (v.right.atPos 2) ∧
    encoding A B rA rB x3 (v.right.atPos 3) ∧ True

def machineShape (A B : Type) (rA : Shape A) (rB : Shape B) : Shape (PathData A B) where
  atGrade k := encoding A B (rA.atGrade k) (rB.atGrade k)
  up := by
    intro a b x v le h
    induction x generalizing v with
    | leaf x0 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rA.up le h.2.1,trivial⟩
    | fork x0 x1 x2 x3 e2 e3 =>
      simp only [encoding] at h ⊢
      exact ⟨h.1,rB.up le h.2.1,h.2.2.1,e2 h.2.2.2.1,e3 h.2.2.2.2.1,trivial⟩

end Diameter.Multiple.PathData

namespace Diameter.Multiple

realize_record Archive
realize_rec readAt by
  intro V D K i t x U
  cases t
  · simp [Safe]
  simp only
  split <;> simp [Safe,reserve] <;> omega

realize_program exposeIndex
realize_program convert
realize_program_with fork by pay_pass
realize_program rawTables

realize_program_with endArchive by
  intros
  simp [finish,Meter.next,rawTables,endpoint,distances]
  omega

realize_rec create by
  intro V D i j k K order ord source b n l r I U
  pay_cases n

realize_program prepared
realize_as assemble by prepared using prepared_ok

end Diameter.Multiple
