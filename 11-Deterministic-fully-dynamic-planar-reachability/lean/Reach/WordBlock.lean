module
public import Reach.RAMBridge

@[expose] public section

/-! Structured blocks for Model.Run. Successful executions record all side conditions for direct and indirect addressing. -/
namespace Reach.Word
open Model

inductive Block where
  | skip
  | lit (a x : Nat)
  | load (a b : Nat)
  | save (a b : Nat)
  | calc (op : BOp) (a b c : Nat)
  | seq (f g : Block)
  | cond (a b : Nat) (f g : Block)
  | loop (a b : Nat) (f : Block)

scoped infixr:64 " ;; " => Block.seq

inductive Exec (w s : Nat) : Block → Mem → Nat → Mem → Prop where
  | skip {M} : Exec w s .skip M 0 M
  | lit {M a x} : a<s → Exec w s (.lit a x) M 1 (put M a (x % 2^w))
  | load {M a b} : a<s → b<s → M b<s →
      Exec w s (.load a b) M 1 (put M a (M (M b)))
  | save {M a b} : a<s → b<s → M a<s →
      Exec w s (.save a b) M 1 (put M (M a) (M b))
  | calc {M op a b c} : a<s → b<s → c<s →
      Exec w s (.calc op a b c) M 1 (put M a (applyOp w op (M b) (M c)))
  | seq {M t N u Q f g} : Exec w s f M t N → Exec w s g N u Q → Exec w s (f ;; g) M (t+u) Q
  | yes {M t N a b f g} : a<s → b<s → M a ≤ M b → Exec w s f M t N →
      Exec w s (.cond a b f g) M (t+2) N
  | no {M t N a b f g} : a<s → b<s → ¬M a ≤ M b → Exec w s g M t N →
      Exec w s (.cond a b f g) M (t+1) N
  | stop {M t N a b f} : Exec w s f M t N → a<s → b<s → N a ≤ N b →
      Exec w s (.loop a b f) M (t+1) N
  | again {M t N u Q a b f} : Exec w s f M t N → a<s → b<s → ¬N a ≤ N b →
      Exec w s (.loop a b f) N u Q → Exec w s (.loop a b f) M (t+1+u) Q

namespace Block

def count : Block → Nat
  | .skip => 0
  | .seq f g => f.count + g.count
  | .cond _ _ f g => 1 + f.count + 1 + g.count
  | .loop _ _ f => f.count + 1
  | _ => 1

def assemble : Block → Nat → Code
  | .skip,_ => []
  | .lit a x,_ => [.const a x]
  | .load a b,_ => [.read a b]
  | .save a b,_ => [.write a b]
  | .calc op a b c,_ => [.calc op a b c]
  | .seq f g,i => f.assemble i ++ g.assemble (i+f.count)
  | .cond a b f g,i =>
    let e := i + 1 + f.count + 1
    let r := e + g.count
    .le a b (i+1) e :: (f.assemble (i+1) ++ .le a a r r :: g.assemble e)
  | .loop a b f,i => f.assemble i ++ [.le a b (i+f.count+1) i]

def code (f : Block) := f.assemble 0 ++ [.halt]

theorem length (f : Block) (i : Nat) : (f.assemble i).length = f.count := by
  induction f generalizing i <;> simp_all [assemble,count] <;> omega

end Block

variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}

def Located (p : Code) (i : Nat) (l : Code) :=
  ∃ a b, a.length = i ∧ p = a ++ l ++ b

variable {l h : Code} {f g : Block} {a b c : Nat} {op : BOp}

theorem Located.here {x : Ins} (z : Located p i (x::l)) : p[i]? = some x := by
  obtain ⟨r,t,rfl,rfl⟩ := z
  simp [List.append_assoc]

theorem Located.left (z : Located p i (l++h)) : Located p i l := by
  obtain ⟨r,t,rfl,rfl⟩ := z
  exact ⟨r,h++t,rfl,by simp [List.append_assoc]⟩

theorem Located.right (z : Located p i (l++h)) : Located p (i+l.length) h := by
  obtain ⟨r,t,rfl,rfl⟩ := z
  exact ⟨r++l,t,List.length_append,by simp [List.append_assoc]⟩

theorem Located.tail {x : Ins} (z : Located p i (x::l)) : Located p (i+1) l :=
  Located.right (l:=[x]) z

theorem Located.after (z : Located p i (f.assemble j ++ l)) : Located p (i+f.count) l := by
  have t := z.right
  rwa [Block.length] at t

end Reach.Word
