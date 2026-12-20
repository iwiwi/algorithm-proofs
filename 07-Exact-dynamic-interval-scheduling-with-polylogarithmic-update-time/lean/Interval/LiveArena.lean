module

public import Interval.LiveMachine

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace RAM

/- The immutable part of a store is an arena of fixed-format cells.
The list is a mathematical array, indexed from zero. Its length is
the bump cursor. A word reference is either a small literal or a
single physical address. No pointer is an extensional data structure. -/
inductive Ptr (τ : Domain) where
  | nil
  | addr (i : Nat)
  | flat (v : Tag τ)
  | hit (limit finish : Point τ)
  | localJob (i : Job τ.T)
deriving Inhabited

structure Links (τ : Domain) where
  a : Ptr τ := .nil
  b : Ptr τ := .nil
  c : Ptr τ := .nil
  d : Ptr τ := .nil
  e : Ptr τ := .nil
  f : Ptr τ := .nil

inductive Header (τ : Domain) where
  | rope (ht : Nat) (edge sample : Tag τ) (cut : Point τ)
  | index
  | locator (limit fence : Point τ)
  | owner (count : Nat)
  | frame (rank : Nat)

structure Cell (τ : Domain) where
  head : Header τ
  refs : Links τ

abbrev Heap (τ : Domain) := List (Cell τ)

def load (h : Heap τ) : Ptr τ → Links τ
  | .addr i => match h[i]? with
    | some cell => cell.refs
    | none => {}
  | _ => {}

/-- Logical interpretation only, absent from the physical store. -/
inductive Object (τ : Domain) where
  | rope (x : Rope τ)
  | index (x : IndexTree τ)
  | locator (x : Locator τ)
  | owner (x : Owner τ)
  | frames (s : Frames τ)

/-- A finite derivation decodes every reachable link. -/
inductive Names (h : Heap τ) : Ptr τ → Object τ → Prop where
  | flat (v) : Names h (.flat v) (.rope (.run v))
  | nilI : Names h .nil (.index .empty)
  | nilL : Names h .nil (.locator .blank)
  | nilO : Names h .nil (.owner .empty)
  | nilF : Names h .nil (.frames [])
  | hit (x y) : Names h (.hit x y) (.locator (.job x y))
  | localJob (i) : Names h (.localJob i) (.owner (.one i))
  | rope {i ht e s k l r a b}
    (get : h[i]? = some ⟨.rope ht e s k,{a,b}⟩)
    (L : Names h a (.rope l)) (R : Names h b (.rope r)) :
    Names h (.addr i) (.rope (.node ht e s k l r))
  | index {i x l r a b c}
    (get : h[i]? = some ⟨.index,{a,b,c}⟩)
    (L : Names h a (.index l)) (R : Names h b (.index r)) (p : Names h c (.rope x)) :
    Names h (.addr i) (.index (.node x l r))
  | locator {i x y l r a b}
    (get : h[i]? = some ⟨.locator x y,{a,b}⟩)
    (L : Names h a (.locator l)) (R : Names h b (.locator r)) :
    Names h (.addr i) (.locator (.node x y l r))
  | owner {i n l r a b}
    (get : h[i]? = some ⟨.owner n,{a,b}⟩)
    (L : Names h a (.owner l)) (R : Names h b (.owner r)) :
    Names h (.addr i) (.owner (.node n l r))
  | frame {i n t u v w o s a b c d e f}
    (get : h[i]? = some ⟨.frame n,{a,b,c,d,e,f}⟩)
    (it : Names h a (.index t)) (il : Names h b (.locator u))
    (mask : Names h c (.index v)) (ends : Names h d (.locator w))
    (own : Names h e (.owner o)) (tail : Names h f (.frames s)) :
    Names h (.addr i) (.frames (⟨n,⟨⟨t,u⟩,v,w,o⟩⟩ :: s))

structure Ref (h : Heap τ) (x : Object τ) where
  ptr : Ptr τ
  ok : Names h ptr x

abbrev R (h : Heap τ) (t : Rope τ) := Ref h (.rope t)
abbrev I (h : Heap τ) (t : IndexTree τ) := Ref h (.index t)
abbrev D (h : Heap τ) (t : Locator τ) := Ref h (.locator t)
abbrev O (h : Heap τ) (t : Owner τ) := Ref h (.owner t)
abbrev F (h : Heap τ) (s : Frames τ) := Ref h (.frames s)

def Ptr.prior (n : Nat) : Ptr τ → Prop
  | .addr j => j < n
  | _ => True

def Links.prior (n : Nat) (p : Links τ) :=
  p.a.prior n ∧ p.b.prior n ∧ p.c.prior n ∧ p.d.prior n ∧ p.e.prior n ∧ p.f.prior n

/-- Even unreachable records cannot have forward or dangling pointers. -/
def Ordered (h : Heap τ) :=
  ∀ (i : Nat) (c : Cell τ), h[i]? = some c → c.refs.prior i

theorem ordered_nil : Ordered ([] : Heap τ) := by simp [Ordered]

theorem Names.prior {h : Heap τ} {p : Ptr τ} {v : Object τ}
    (a : Names h p v) : p.prior h.length := by
  cases a <;> first | trivial | exact (List.getElem?_eq_some_iff.mp (by assumption)).choose

structure Ext (h g : Heap τ) (n : Nat) : Prop where
  keep : h <+: g
  order : Ordered h → Ordered g
  size : g.length ≤ h.length+n

variable {h g f : Heap τ} {n m c : Nat}

theorem Ext.refl (h : Heap τ) (n : Nat := 0) : Ext h h n :=
  ⟨List.prefix_refl _,id,Nat.le_add_right ..⟩

theorem Ext.one (h : Heap τ) (x : Cell τ) (back : x.refs.prior h.length) :
    Ext h (h ++ [x]) 1 := by
  refine ⟨List.prefix_append ..,?_,by simp⟩
  intro ord i c e
  by_cases hi : i < h.length
  · rw [List.getElem?_append_left hi] at e
    exact ord i c e
  have := (List.getElem?_eq_some_iff.mp e).choose
  simp only [List.length_append,List.length_cons,List.length_nil] at this
  have eq : i = h.length := by omega
  subst i
  rw [List.getElem?_concat_length] at e
  exact Option.some.inj e ▸ back

theorem Ext.add (x : Ext h g n) (y : Ext g f m) : Ext h f (n+m) :=
  ⟨x.keep.trans y.keep,y.order ∘ x.order,by have := x.size; have := y.size; omega⟩

theorem Ext.weaken (x : Ext h g n) (le : n ≤ m) : Ext h g m :=
  ⟨x.keep,x.order,Nat.le_trans x.size (Nat.add_le_add_left le _)⟩

theorem Ext.lookup (x : Ext h g n) {i : Nat} {cell : Cell τ}
    (e : h[i]? = some cell) : g[i]? = some cell := by
  obtain ⟨l,rfl⟩ := x.keep
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose]
  exact e

theorem Names.extend {p : Ptr τ} {v : Object τ} (a : Names h p v)
    (x : Ext h g n) : Names g p v := by
  induction a with
  | flat => exact .flat _
  | nilI => exact .nilI
  | nilL => exact .nilL
  | nilO => exact .nilO
  | nilF => exact .nilF
  | hit => exact .hit ..
  | localJob => exact .localJob _
  | rope e _ _ l r => exact .rope (x.lookup e) l r
  | index e _ _ _ l r p => exact .index (x.lookup e) l r p
  | locator e _ _ l r => exact .locator (x.lookup e) l r
  | owner e _ _ l r => exact .owner (x.lookup e) l r
  | frame e _ _ _ _ _ _ t u v w o b => exact .frame (x.lookup e) t u v w o b

def Ref.up {v : Object τ} (p : Ref h v) (x : Ext h g n) : Ref g v :=
  ⟨p.ptr,p.ok.extend x⟩

/-- Address-passing program. The final field contains actual physical
pointers in the output heap. The prefix and size proofs are erased. -/
structure Run (h : Heap τ) (n : Nat) (B : Heap τ → Type) where
  dst : Heap τ
  grew : Ext h dst n
  result : B dst

def Run.pure {B : Heap τ → Type} (x : B h) : Run h n B :=
  ⟨h,Ext.refl h n,x⟩

def Run.budget {B : Heap τ → Type} (v : Run h n B) (e : n ≤ m) : Run h m B :=
  ⟨v.dst,v.grew.weaken e,v.result⟩

def Run.pre {B : Heap τ → Type} (v : Run g n B) (a : Ext h g m)
    (e : m+n ≤ c) : Run h c B :=
  ⟨v.dst,(a.add v.grew).weaken e,v.result⟩

end RAM
end Interval.Live
