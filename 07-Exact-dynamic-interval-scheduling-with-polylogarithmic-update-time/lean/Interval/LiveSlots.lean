module

public import Interval.LiveEval

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

/-- A sparse trie grows only along previously missing search paths.
An item containing none remains an allocated reusable leaf. -/
inductive Shape : Nat → Slots τ → Prop where
  | nil (d) : Shape d .nil
  | item (v) : Shape 0 (.item v)
  | fork {d l r} : Shape d l → Shape d r → Shape (d+1) (.fork l r)

def nodes : Slots τ → Nat
  | .nil => 0
  | .item _ => 1
  | .fork l r => 1 + nodes l + nodes r

variable {s : Slots τ} {d : Nat}

theorem Shape.nodes_le (ok : Shape d s) : nodes s+1 ≤ 2*2^d := by
  induction ok with
  | nil d => have : 0 < 2^d := Nat.pow_pos (by decide); rw [nodes]; omega
  | item => simp [nodes]
  | fork _ _ il ir => rw [nodes,Nat.pow_succ]; omega

theorem Shape.branch (ok : Shape (d+1) s) :
    Shape d s.left ∧ Shape d s.right ∧
      nodes s ≤ 1+nodes s.left+nodes s.right ∧ nodes s.left+nodes s.right ≤ nodes s := by
  cases ok with
  | nil => exact ⟨.nil _,.nil _,by simp [nodes,Slots.left,Slots.right]⟩
  | fork a b => exact ⟨a,b,by simp [nodes,Slots.left,Slots.right]⟩

theorem Shape.update (ok : Shape d s) (k : Nat) (v : Option (Job τ.T)) :
    Shape d (s.set v d k) ∧ nodes s ≤ nodes (s.set v d k) ∧
      nodes (s.set v d k) ≤ nodes s + (d+1) := by
  induction d generalizing s k with
  | zero =>
    cases ok <;> exact ⟨.item v,by simp [nodes,Slots.set]⟩
  | succ d ih =>
    obtain ⟨l,r,a,b⟩ := ok.branch
    rw [Slots.set]
    split
    · obtain ⟨good,c,f⟩ := ih l k
      exact ⟨.fork good r,by rw [nodes]; omega⟩
    · obtain ⟨good,c,f⟩ := ih r (k-2^d)
      exact ⟨.fork l good,by rw [nodes]; omega⟩

def lookup (s : Slots τ) : Nat → Nat → Proc (Option (Job τ.T))
  | 0,_ => .pure s.value
  | d+1,k =>
    let z := if k < 2^d then lookup s.left d k else lookup s.right d (k-2^d)
    ⟨z.value,call z.code⟩

def assign (s : Slots τ) (v : Option (Job τ.T)) : Nat → Nat → Proc (Slots τ)
  | 0,_ => .pure (.item v)
  | d+1,k =>
    if k < 2^d then
      let z := assign s.left v d k
      ⟨.fork z.value s.right,call z.code⟩
    else
      let z := assign s.right v d (k-2^d)
      ⟨.fork s.left z.value,call z.code⟩

theorem lookup_ok (s : Slots τ) (d k : Nat) :
    Exact (lookup s d k) (s.read d k) (d+1) (d+1) := by
  induction d generalizing s k with
  | zero => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | succ d ih =>
    rw [lookup,Slots.read]
    split
    · obtain ⟨h,e,b⟩ := ih s.left k
      exact ⟨h,by rw [← e]; simp [Nat.add_comm],by simp only [call_high]; omega⟩
    · obtain ⟨h,e,b⟩ := ih s.right (k-2^d)
      exact ⟨h,by rw [← e]; simp [Nat.add_comm],by simp only [call_high]; omega⟩

theorem assign_ok (s : Slots τ) (v : Option (Job τ.T)) (d k : Nat) :
    Exact (assign s v d k) (s.set v d k) (d+1) (d+1) := by
  induction d generalizing s k with
  | zero => exact ⟨rfl,rfl,Nat.le_refl _⟩
  | succ d ih =>
    rw [assign,Slots.set]
    split
    · obtain ⟨h,e,b⟩ := ih s.left k
      exact ⟨by simp only [h],by simp only [call_time,e]; omega,by simp only [call_high]; omega⟩
    · obtain ⟨h,e,b⟩ := ih s.right (k-2^d)
      exact ⟨by simp only [h],by simp only [call_time,e]; omega,by simp only [call_high]; omega⟩

def tabulate (w : Params) : Pool τ.T → Proc (Slots τ)
  | [] => .pure .nil
  | i::xs =>
    let t := tabulate w xs
    let z := assign t.value (some i) w.w i.key
    ⟨z.value,call (t.code ⋄ z.code)⟩

theorem dictionary_shape (w : Params) (xs : Pool τ.T) :
    Shape w.w (dictionary w xs) := by
  induction xs with
  | nil => exact .nil _
  | cons i xs ih => exact (ih.update i.key (some i)).1

theorem tabulate_ok (w : Params) (xs : Pool τ.T) :
    Exact (tabulate w xs) (dictionary w xs)
      (1+xs.length+line w*xs.length) (1+xs.length+line w) := by
  induction xs with
  | nil => exact ⟨rfl,by simp [tabulate,Proc.pure],by simp [tabulate,Proc.pure]⟩
  | cons i xs ih =>
    obtain ⟨a,b,c⟩ := ih
    obtain ⟨e,u,v⟩ := assign_ok (dictionary w xs) (some i) w.w i.key
    simp only [tabulate,dictionary,a,List.length_cons]
    exact ⟨e,by simp only [call_time,Trace.time,b,u,Nat.mul_succ,line]; omega,
      by simp only [call_high,Trace.high,line] at *; omega⟩

theorem shape_stage {w : Params} {u : Core τ} (ok : Shape w.w u.slots)
    (e : Edit τ.T) :
    let v := stage w u e
    Shape w.w v.core.slots ∧ nodes u.slots ≤ nodes v.core.slots ∧
      nodes v.core.slots ≤ nodes u.slots+line w := by
  cases e with
  | put i => exact ok.update i.key (some i)
  | del k =>
    rw [stage]
    split
    · exact ⟨ok,Nat.le_refl _,Nat.le_add_right ..⟩
    · rename_i i _
      exact ok.update i.key none

theorem shape_init (w : Params) (xs : Pool τ.T) :
    Shape w.w (openStore w xs).state.core.slots :=
  dictionary_shape w xs

theorem shape_edit {w : Params} {s : Store τ} (ok : Shape w.w s.core.slots)
    (e : Edit τ.T) :
    Shape w.w (advance w s e).state.core.slots := by
  have after := (shape_stage ok e).1
  simp only [advance,close]
  split
  · split <;> exact after
  · exact dictionary_shape ..
end Eval
end Interval.Live
