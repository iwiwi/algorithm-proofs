module

public import Interval.RegisterBuffers

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

def ItemFit (m : Nat) : Option (J τ) → Prop
  | none => True
  | some i => i.key ≤ m

def JobsFit (m : Nat) : Jobs τ → Prop
  | [] => True
  | i::xs => i.key ≤ m ∧ JobsFit m xs

def TokenFit (m : Nat) (x : Token τ) := x.role ≤ m ∧ x.slot ≤ m

def ToksFit (m : Nat) : Toks τ → Prop
  | [] => True
  | x::xs => TokenFit m x ∧ ToksFit m xs

def FenceFit (m : Nat) : Fence τ → Prop
  | none => True
  | some x => TokenFit m x

def TreeFit (m : Nat) : Tree τ → Prop
  | .empty => True
  | .node n x l r => n ≤ m ∧ n = l.size+1+r.size ∧ TokenFit m x ∧
    TreeFit m l ∧ TreeFit m r

structure SlotsFit (m : Nat) (s : Slots τ) : Prop where
  count : nodes s ≤ m
  keys : Phys.Entries (m+1) s

structure CtlFit (m d : Nat) (s : Ctl τ) : Prop where
  tree : TreeFit m s.tree
  stack : Pointer m d s.stack
  slots : SlotsFit m s.slots

structure StateFit (m d : Nat) (s : State τ) : Prop where
  ctl : CtlFit m d s.ctl
  age : s.age ≤ m
  seed : s.seed ≤ m
  delta : s.delta ≤ m
  cache : s.cached ≤ 2*m

structure DoneFit (m d : Nat) (z : Done τ) : Prop where
  state : StateFit m d z.state
  middle : CtlFit m d z.middle
  dropped : z.dropped ≤ m

variable {n m d : Nat} {s : Slots τ} {t l r : Tree τ} {x : Token τ} {i : J τ}

theorem token (ok : i.key ≤ m) : TokenFit m (finish i) := ⟨Nat.zero_le _,ok⟩

theorem TreeFit.size (p : TreeFit m t) : t.size = vertices t ∧ t.size ≤ m := by
  induction t with
  | empty => exact ⟨rfl,Nat.zero_le _⟩
  | node a x l r il ir =>
    obtain ⟨u,e,_,left,right⟩ := p
    exact ⟨e.trans (by rw [(il left).1,(ir right).1]; rfl),u⟩

theorem TreeFit.fork (key : TokenFit m x) (a : TreeFit m l) (b : TreeFit m r)
    (bound : vertices l + 1 + vertices r ≤ m) : TreeFit m (Tree.fork x l r) :=
  ⟨by rw [a.size.1,b.size.1]; exact bound,rfl,key,a,b⟩

theorem SlotsFit.left (ok : SlotsFit m s) : SlotsFit m s.left := by
  refine ⟨?_,ok.keys.left⟩
  have := ok.count
  cases s <;> simp only [Slots.left,nodes] at * <;> omega

theorem SlotsFit.right (ok : SlotsFit m s) : SlotsFit m s.right := by
  refine ⟨?_,ok.keys.right⟩
  have := ok.count
  cases s <;> simp only [Slots.right,nodes] at * <;> omega

theorem SlotsFit.item (ok : SlotsFit m s) : ItemFit m s.value := by
  have := ok.keys
  cases s with
  | item v =>
    cases v with
    | none => trivial
    | some i => exact Nat.le_of_lt_succ this
  | _ => trivial

theorem item {v : Option (J τ)} (lit : 1 ≤ m) (p : ItemFit m v) :
    SlotsFit m (Slots.item (τ:=τ) v) := by
  refine ⟨lit,?_⟩
  cases v with
  | none => trivial
  | some => exact Nat.lt_succ_of_le p

end Registers
end Engine
end Interval.Live
