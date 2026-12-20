module

public import Interval.LiveRegionBounds

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
variable {τ : Domain}

namespace Phys

/- The addressed machine has no frame trees in its store. Each frame
is addressed by a single Ptr. The mathematical memory is a flat
sequence with a cursor and constant-time random access. -/

def boundFor (n : Nat) := 8*(n+1)

def Atom (B : Nat) : Ptr τ → Prop
  | .nil | .addr _ => True
  | .flat v => Mark B v
  | .hit x y => Side x ∧ Center y
  | .localJob i => i.key < B

def Field (B i : Nat) : Header τ → Prop
  | .rope ht e s k => ht ≤ i+1 ∧ Mark B e ∧ Mark B s ∧ Side k
  | .index => True
  | .locator x y => Side x ∧ Side y
  | .owner k | .frame k => k ≤ B

def Sized (B i : Nat) (c : Cell τ) :=
  Field B i c.head ∧ Atom B c.refs.a ∧ Atom B c.refs.b ∧ Atom B c.refs.c ∧
    Atom B c.refs.d ∧ Atom B c.refs.e ∧ Atom B c.refs.f

structure Clean (B : Nat) (h : Heap τ) : Prop where
  order : RAM.Ordered h
  size : ∀ (i : Nat) (c : Cell τ), h[i]? = some c → Sized B i c

structure Grows (B : Nat) (h g : Heap τ) (c : Nat) : Prop where
  ext : Ext h g c
  clean : Clean B g

variable {h g f : Heap τ} {B n m d : Nat}

theorem clean_empty (B : Nat) : Clean B ([] : Heap τ) :=
  ⟨ordered_nil,by simp⟩

theorem Clean.id (a : Clean B h) (n : Nat := 0) : Grows B h h n :=
  ⟨Ext.refl _ _,a⟩

theorem Grows.add (x : Grows B h g n) (y : Grows B g f m) : Grows B h f (n+m) :=
  ⟨x.ext.add y.ext,y.clean⟩

theorem Grows.le (x : Grows B h g n) (a : n ≤ m) : Grows B h g m :=
  ⟨x.ext.weaken a,x.clean⟩

theorem Grows.lift (x : Grows B h g n) {p : Ptr τ} {t : Object τ}
    (ok : Names h p t) : Names g p t := ok.extend x.ext

theorem Clean.push (ok : Clean B h) (c : Cell τ)
    (back : c.refs.prior h.length) (fits : Sized B h.length c) :
    Grows B h (h ++ [c]) 1 := by
  have ext := Ext.one h c back
  refine ⟨ext,ext.order ok.order,?_⟩
  intro i cell p
  by_cases lt : i < h.length
  · rw [List.getElem?_append_left lt] at p
    exact ok.size i cell p
  have len := (List.getElem?_eq_some_iff.mp p).choose
  rw [List.length_append] at len
  have eq : i = h.length := by simp only [List.length_cons,List.length_nil] at len; omega
  subst i
  rw [List.getElem?_concat_length] at p
  exact Option.some.inj p ▸ fits

/-- Result of an actual arena transformer. The trace is a cost
interpretation. It does not appear in any addressable field. -/
structure Op (τ : Domain) (α : Type) where
  mem : Heap τ
  value : α
  code : Trace

def Op.only {α : Type} (h : Heap τ) (v : α) : Op τ α := ⟨h,v,leaf⟩
def Op.same {α : Type} (h : Heap τ) (v : α) : Op τ α := ⟨h,v,.done⟩

def push (h : Heap τ) (head : Header τ) (p : Links τ) : Op τ (Ptr τ) :=
  ⟨h ++ [⟨head,p⟩],.addr h.length,.done⟩

def level : Ptr τ → Nat
  | .addr i => i+1
  | _ => 0

theorem prior_level {p : Ptr τ} {n : Nat} (a : p.prior n) : level p ≤ n := by
  cases p <;> first | exact Nat.zero_le _ | exact a

theorem enough {p : Ptr τ} {t : Object τ} (a : Names h p t) : level p ≤ h.length :=
  prior_level a.prior

theorem down {p : Ptr τ} {i d : Nat} (a : p.prior i) (b : i+1 ≤ d+1) : level p ≤ d :=
  Nat.le_trans (prior_level a) (Nat.le_of_succ_le_succ b)

abbrev NamesR (h : Heap τ) (p : Ptr τ) (t : Rope τ) := Names h p (.rope t)
abbrev NamesI (h : Heap τ) (p : Ptr τ) (t : IndexTree τ) := Names h p (.index t)
abbrev NamesD (h : Heap τ) (p : Ptr τ) (t : Locator τ) := Names h p (.locator t)
abbrev NamesO (h : Heap τ) (p : Ptr τ) (t : Owner τ) := Names h p (.owner t)
abbrev NamesF (h : Heap τ) (p : Ptr τ) (s : Frames τ) := Names h p (.frames s)

end Phys
end Interval.Live
