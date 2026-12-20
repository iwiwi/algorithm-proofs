module

public import Interval.PhysRegion

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

inductive Cargo (τ : Domain) where
  | empty
  | one (i : Job τ.T)
  | node (count : Nat) (l r : Ptr τ)

def cargo (h : Heap τ) : Ptr τ → Cargo τ
  | .localJob i => .one i
  | .addr i => match h[i]? with
    | some ⟨.owner k,p⟩ => .node k p.a p.b
    | _ => .empty
  | _ => .empty

def count (h : Heap τ) (p : Ptr τ) : Nat :=
  match cargo h p with
  | .empty => 0
  | .one _ => 1
  | .node k .. => k

variable {h : Heap τ} {p q : Ptr τ} {s t : Owner τ} {n B : Nat}

theorem count_eq (a : NamesO h p s) : count h p = s.count := by
  cases a with
  | nilO | localJob => rfl
  | owner e _ _ => simp only [count,cargo,e]; rfl

def enumerate (h : Heap τ) : Nat → Ptr τ → Proc (Pool τ.T)
  | 0,_ => .pure []
  | n+1,p =>
    match cargo h p with
    | .empty => .pure []
    | .one i => ⟨[i],.hold 1 leaf⟩
    | .node m l r =>
      if m = 0 then .pure []
      else
        let a := enumerate h n l
        let b := enumerate h n r
        ⟨a.value++b.value,call (a.code ⋄ .hold a.value.length b.code ⋄
          .hold (2*a.value.length+b.value.length) (scanList a.value))⟩

theorem enumerate_eq (ord : RAM.Ordered h) (a : NamesO h p s) (f : level p < n) :
    enumerate h n p = Eval.enumerate s := by
  induction n generalizing p s with
  | zero => omega
  | succ n ih =>
    cases a with
    | nilO | localJob => rfl
    | owner e l r =>
      obtain ⟨i,j⟩ := descend_pair ord e f
      simp only [enumerate,cargo,e,Eval.enumerate,ih l i,ih r j]

theorem enumerate_value (s : Owner τ) : (Eval.enumerate s).value = s.jobs := by
  induction s with
  | empty | one => rfl
  | node _ _ _ il ir =>
    simp only [Eval.enumerate,Owner.jobs,il,ir]
    split <;> rfl

theorem atom_owner (a : NamesO h p s) (e : Keys n s.jobs) (le : n ≤ B) : Atom B p := by
  cases a with
  | nilO | owner => trivial
  | localJob i => exact Nat.lt_of_lt_of_le (e i (List.mem_cons_self ..)) le

theorem atom_index {w : IndexTree τ} (a : NamesI h p w) (B : Nat) : Atom B p := by
  cases a <;> trivial

theorem atom_dir {w : Locator τ} (a : NamesD h p w) (b : Directory w) (B : Nat) : Atom B p := by
  cases a with
  | nilL | locator => trivial
  | hit => cases b with | job i j => exact ⟨i,j⟩

def pair (h : Heap τ) (p q : Ptr τ) :=
  push h (.owner (count h p+count h q)) {a:=p,b:=q}

theorem pair_ok (ok : Clean B h) (le : n ≤ B)
    (a : NamesO h p s) (u : Keys n s.jobs)
    (b : NamesO h q t) (v : Keys n t.jobs) (size : s.count+t.count ≤ B) :
    Grows B h (pair h p q).mem 1 ∧ NamesO (pair h p q).mem (pair h p q).value (.pair s t) := by
  let c : Cell τ := ⟨.owner (s.count+t.count),{a:=p,b:=q}⟩
  have z := ok.push c ⟨a.prior,b.prior,trivial,trivial,trivial,trivial⟩
    ⟨size,atom_owner a u le,atom_owner b v le,trivial,trivial,trivial,trivial⟩
  rw [pair,count_eq a,count_eq b]
  exact ⟨z,.owner List.getElem?_concat_length (z.lift a) (z.lift b)⟩

end Phys
end Interval.Live
