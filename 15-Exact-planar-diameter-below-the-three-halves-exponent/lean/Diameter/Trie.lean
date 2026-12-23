module

public import Diameter.Bisection

@[expose] public section

/-!
# Persistent integer dictionaries

The path reads the low bit first. Zero denotes the current node, so an
address needs no terminator bit and the root stores the entry for zero.
Construction of an update copies the path and shares its siblings.
-/

namespace Diameter

inductive Trie (A : Type) where
  | empty
  | node (v : A) (even odd : Trie A)
  deriving Inhabited

namespace Trie

variable {A : Type} [Inhabited A]

def value : Trie A → A
  | .empty => default
  | .node v _ _ => v

def left : Trie A → Trie A
  | .empty => .empty
  | .node _ l _ => l

def right : Trie A → Trie A
  | .empty => .empty
  | .node _ _ r => r

def child (t : Trie A) (i : Nat) := if i%2 = 0 then t.left else t.right

def key : Trie A → Nat → Meter A
  | t, i =>
    if h : i = 0 then ⟨t.value,1⟩
    else (key (t.child i) (i/2)).add 1
termination_by _ i => i
decreasing_by omega

def put (t : Trie A) (i : Nat) (a : A) : Meter (Trie A) :=
  if h : i = 0 then ⟨.node a t.left t.right,1⟩
  else
    let u := put (t.child i) (i/2) a
    if i%2 = 0 then ⟨.node t.value u.out t.right,u.work+1⟩
    else ⟨.node t.value t.left u.out,u.work+1⟩
termination_by i
decreasing_by omega

theorem key_cost (t : Trie A) {i h : Nat} (hi : i < 2^h) : (t.key i).work ≤ h+1 := by
  induction h generalizing i t with
  | zero =>
    have : i = 0 := by simp at hi; omega
    subst i
    rw [key]
    simp
  | succ h ih =>
    rw [Nat.pow_succ] at hi
    rw [key]
    split
    · simp
    have := ih (t.child i) (i:=i/2) (by omega)
    rw [Meter.add_work]; omega

theorem put_cost (t : Trie A) (a : A) {i h : Nat} (hi : i < 2^h) :
    (t.put i a).work ≤ h+1 := by
  induction h generalizing i t with
  | zero =>
    have : i = 0 := by simp at hi; omega
    subst i
    rw [put]
    simp
  | succ h ih =>
    rw [Nat.pow_succ] at hi
    rw [put]
    split
    · simp
    have := ih (t.child i) (i:=i/2) (by omega)
    dsimp only
    split <;> dsimp only <;> omega

theorem key_empty (i : Nat) : (key (empty : Trie A) i).out = default := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [key]
    split
    · rfl
    rw [Meter.add_out]
    have : (empty : Trie A).child i = empty := by simp [child,left,right]
    rw [this]
    exact ih _ (by omega)

theorem key_put (t : Trie A) (i j : Nat) (a : A) :
    ((t.put i a).out.key j).out = if j = i then a else (t.key j).out := by
  induction j using Nat.strongRecOn generalizing i t with
  | ind j ih =>
    by_cases z : j = 0
    · subst j
      by_cases e : i = 0
      · subst i
        simp [put,key,value]
      rw [put,key,key.eq_1 t 0]
      simp only [e,↓reduceDIte,eq_comm (a:=0) (b:=i),ite_false]
      split <;> rfl
    by_cases e : i = 0
    · subst i
      rw [put,key,key.eq_1 t j]
      simp [z,child,left,right]
    rw [put,key,key.eq_1 t j]
    have step := ih (j/2) (by omega) (t.child i) (i/2)
    simp only [e,z,↓reduceDIte,Meter.add_out]
    by_cases p : i%2 = 0 <;> by_cases q : j%2 = 0
    · have eq : j/2 = i/2 ↔ j = i := by omega
      simpa [child,p,q,left,right,eq] using step
    · have ne : j ≠ i := by omega
      simp [child,p,q,left,right,ne]
    · have ne : j ≠ i := by omega
      simp [child,p,q,left,right,ne]
    · have eq : j/2 = i/2 ↔ j = i := by omega
      simpa [child,p,q,left,right,eq] using step

@[simp] theorem same (t : Trie A) (i : Nat) (a : A) :
    ((t.put i a).out.key i).out = a := by simp [key_put]

theorem other (t : Trie A) {i j : Nat} (a : A) (h : j ≠ i) :
    ((t.put i a).out.key j).out = (t.key j).out := by simp [key_put,h]

end Trie

/-- Injective unsigned key for a signed integer. -/
def signedKey : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

theorem signedKey_injective {x y : Int} (h : signedKey x = signedKey y) : x = y := by
  cases x <;> cases y <;> simp only [signedKey] at h <;> first | (congr 1 <;> omega) | omega

theorem signedKey_small (x : Int) : signedKey x ≤ 2*x.natAbs := by
  cases x with
  | ofNat n => exact Nat.le_refl _
  | negSucc n => change 2*n+1 ≤ 2*(n+1); omega

end Diameter
