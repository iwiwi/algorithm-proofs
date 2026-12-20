module

public import DynamicLIS.MachineOps
public import DynamicLIS.RopeSpace

@[expose] public section

/-! A measured sequence is represented by an immutable binary tree. The
balance condition counts leaves even when a leaf represents a long interval.
Logical values are never supplied as extra inputs to a machine routine. -/
set_option autoImplicit false
namespace DynamicLIS.Measured
open Machine
open Rope (Ratio levels)

structure Schema (K T : Type) where
  atom : List T → Value K → Prop
  summary : List T → Value K
  empty : summary [] = .nat 0
  valid : List T → Prop
  pre : ∀ {xs ys}, valid (xs ++ ys) → valid xs
  post : ∀ {xs ys}, valid (xs ++ ys) → valid ys

variable {K T : Type} {M : Schema K T} {xs ys : List T} {p q e : Value K}
  {a b i j W t : Nat} {self f mix : Code}

def box (M : Schema K T) (a : Nat) (xs : List T) (p : Value K) : Value K :=
  .pair (.pair (.nat a) (.pair (.nat xs.length) (M.summary xs))) p

inductive Node (M : Schema K T) : Nat → List T → Value K → Prop where
  | empty : Node M 0 [] (box M 0 [] (.nat 0))
  | tip {xs : List T} {u : Value K} : 0 < xs.length → M.atom xs u → Node M 1 xs (box M 1 xs u)
  | fork {a b : Nat} {xs ys : List T} {p q : Value K} : Node M a xs p → Node M b ys q → Ratio a b →
    Node M (a+b) (xs++ys) (box M (a+b) (xs++ys) (.pair p q))

def Stores (M : Schema K T) (xs : List T) (p : Value K) := ∃ a,Node M a xs p

theorem Node.count (h : Node M a xs p) : a ≤ xs.length := by
  induction h with
  | empty => exact Nat.le_refl _
  | tip h _ => exact h
  | fork _ _ _ ih ij => rw [List.length_append]; exact Nat.add_le_add ih ij

theorem Node.zero (h : Node M a xs p) (hz : a=0) : xs=[] ∧ p=box M 0 [] (.nat 0) := by
  cases h with
  | empty => exact ⟨rfl,rfl⟩
  | tip => contradiction
  | fork _ _ hr => have := hr.pos; omega

theorem Node.positive (h : Node M a xs p) (hx : 0<xs.length) : 0<a := by
  by_cases ha : a=0
  · rw [(h.zero ha).1] at hx; contradiction
  omega

theorem Node.data (h : Node M a xs p) : ∃ u,p=box M a xs u := by
  cases h <;> exact ⟨_,rfl⟩

theorem Node.children (h : Node M a xs p) (ha : 1<a) :
    ∃ i j us vs l r, Node M i us l ∧ Node M j vs r ∧ Ratio i j ∧
      a=i+j ∧ xs=us++vs ∧ p=box M a xs (.pair l r) := by
  cases h with
  | empty | tip => omega
  | fork hl hr hs => exact ⟨_,_,_,_,_,_,hl,hr,hs,rfl,rfl,rfl⟩

theorem Node.one (h : Node M 1 xs p) : ∃ u, M.atom xs u ∧ p=box M 1 xs u := by
  generalize he : 1=n at h
  cases h with
  | empty => contradiction
  | tip _ hu => exact ⟨_,hu,rfl⟩
  | fork _ _ hs => obtain ⟨_,_,_⟩ := hs; omega

theorem Schema.take (hv : M.valid xs) (i : Nat) : M.valid (xs.take i) :=
  M.pre (ys := xs.drop i) (by rwa [List.take_append_drop])

theorem Schema.drop (hv : M.valid xs) (i : Nat) : M.valid (xs.drop i) :=
  M.post (xs := xs.take i) (by rwa [List.take_append_drop])

def wt (f : Code) := f.getL.getL
def len (f : Code) := f.getL.getR.getL
def agg (f : Code) := f.getL.getR.getR
def lc (f : Code) := f.getR.getL
def rc (f : Code) := f.getR.getR
def boxCode (weight size data body : Code) :=
  Code.pair (.pair weight (.pair size data)) body
def empty := boxCode .zero .zero .zero .zero
def lo := Code.op .left
def hi := Code.op .right

variable [LT K] [DecidableLT K]

theorem Node.weight (h : Node M a xs p) (hp : Runs W self f e p t) :
    Runs W self (wt f) e (.nat a) (t+6) := by
  obtain ⟨u,rfl⟩ := h.data
  exact hp.getL.getL

theorem Node.size (h : Node M a xs p) (hp : Runs W self f e p t) :
    Runs W self (len f) e (.nat xs.length) (t+9) := by
  obtain ⟨u,rfl⟩ := h.data
  exact hp.getL.getR.getL

theorem Node.measure (h : Node M a xs p) (hp : Runs W self f e p t) :
    Runs W self (agg f) e (M.summary xs) (t+9) := by
  obtain ⟨u,rfl⟩ := h.data
  exact hp.getL.getR.getR

theorem empty_ok : Runs W self empty e (box M 0 [] (.nat 0)) 13 := by
  simp only [box,M.empty]
  exact (Runs.zero.pair (Runs.zero.pair Runs.zero)).pair Runs.zero

/-- The proof for a summary program is required on contiguous pieces in
the domain of the schema. There is no general summary oracle. -/
structure Mixer (M : Schema K T) (W : Nat) (mix : Code) (u : Nat) : Prop where
  big : 3 ≤ W
  run : ∀ {xs ys : List T} {caller}, 0 < xs.length → 0 < ys.length →
    M.valid (xs++ys) → (xs++ys).length ≤ W →
    Runs W caller mix (.pair (M.summary xs) (M.summary ys)) (M.summary (xs++ys)) u

def link (mix : Code) :=
  boxCode (.sum (wt lo) (wt hi)) (.sum (len lo) (len hi))
    (.thenDo (.pair (agg lo) (agg hi)) mix) .copy

variable {u v : Nat}

theorem Mixer.link (m : Mixer M W mix u) (hx : Node M a xs p) (hy : Node M b ys q)
    (hr : Ratio a b) (hv : M.valid (xs++ys)) (hw : (xs++ys).length ≤ W) :
    Runs W self (Measured.link mix) (.pair p q)
      (box M (a+b) (xs++ys) (.pair p q)) (u+100) := by
  have h := m.run (caller := self) (Nat.lt_of_lt_of_le hr.pos hx.count)
    (Nat.lt_of_lt_of_le hr.flip.pos hy.count) hv hw
  rw [List.length_append] at hw
  have hl : Runs W self lo (.pair p q) p 1 := .left
  have hh : Runs W self hi (.pair p q) q 1 := .right
  have ha := (hx.weight hl).sum (hy.weight hh) (Nat.le_trans (Nat.add_le_add hx.count hy.count) hw)
  have hb := (hx.size hl).sum (hy.size hh) hw
  have hc := ((hx.measure hl).pair (hy.measure hh)).seq h
  rw [box,List.length_append]
  exact ((ha.pair (hb.pair hc)).pair Runs.copy).weaken (by omega)

end DynamicLIS.Measured
