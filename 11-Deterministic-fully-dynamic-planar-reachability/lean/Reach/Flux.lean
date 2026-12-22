module
public import Reach.Core

@[expose] public section

/-! Parity of a labeled multigraph, over Boolean functions.
Labels distinguish parallel edges and loops have zero column. -/
namespace Reach.Flux

abbrev Signal (X : Type) := X → Bool
abbrev Ends (X E : Type) := E → X × X

def plus {X : Type} (x y : Signal X) : Signal X := fun a => x a ^^ y a
def zero {X : Type} : Signal X := fun _ => false
def unit {X : Type} [DecidableEq X] (x : X) : Signal X := fun a => decide (a = x)

variable {X E : Type}

theorem plus_self (a : Signal X) : plus a a = zero := by funext x; simp [plus,zero]
theorem left_zero (a : Signal X) : plus zero a = a := by funext x; simp [plus,zero]
theorem right_zero (a : Signal X) : plus a zero = a := by funext x; simp [plus,zero]
theorem recover (a b : Signal X) : plus a (plus a b) = b := by
  funext x; simp [plus]

theorem combine (a b c : Signal X) : plus (plus a b) (plus b c) = plus a c := by
  funext x; simp [plus,← Bool.xor_assoc (b x)]

theorem swap (a b : Signal X) : plus a b = plus b a := by
  funext x; exact Bool.xor_comm _ _

theorem regroup (a b c d : Signal X) :
    plus (plus a b) (plus c d) = plus (plus a c) (plus b d) := by
  funext x; simp only [plus,Bool.xor_assoc]; rw [Bool.xor_left_comm (b x)]

def meets (p : Ends X E) (e : E) (x : X) :=
  x = (p e).1 ∨ x = (p e).2

def joins (p : Ends X E) (e : E) (x y : X) :=
  p e = (x,y) ∨ p e = (y,x)

def links (p : Ends X E) (ok : E → Prop) : Rel X :=
  fun x y => ∃ e, ok e ∧ joins p e x y

def delta (p : Ends X E) (color : Signal X) : Signal E :=
  fun e => color (p e).1 ^^ color (p e).2

theorem delta_pair {p : Ends X E} {x y : X} {e : E} (h : joins p e x y) (c : Signal X) :
    delta p c e = (c x ^^ c y) := by
  unfold delta
  rcases h with h | h
  · rw [h]
  · rw [h]; exact Bool.xor_comm _ _

variable [DecidableEq X]
def column (p : Ends X E) (e : E) :=
  plus (unit (p e).1) (unit (p e).2)

def bit (p : Ends X E) (e : E) (b : Bool) : Signal X := fun x => b && column p e x

def balance (p : Ends X E) : List E → Signal E → Signal X
  | [],_ => zero
  | e::es,s => plus (bit p e (s e)) (balance p es s)

variable {p : Ends X E} {L : List E}

theorem column_pair {x y : X} {e : E} (h : joins p e x y) :
    column p e = plus (unit x) (unit y) := by
  unfold column
  rcases h with h | h
  · rw [h]
  · rw [h]; exact swap _ _

theorem bit_false (p : Ends X E) (e : E) : bit p e false = zero := by
  funext x; simp [bit,zero]

theorem bit_true (p : Ends X E) (e : E) : bit p e true = column p e := by
  funext x; simp [bit]

theorem bit_sum (p : Ends X E) (e : E) (b c : Bool) :
    bit p e (b ^^ c) = plus (bit p e b) (bit p e c) := by
  funext x; exact Bool.and_xor_distrib_right _ _ _

theorem sum (p : Ends X E) (L : List E) (s t : Signal E) :
    balance p L (plus s t) = plus (balance p L s) (balance p L t) := by
  induction L with
  | nil => simp [balance,plus_self]
  | cons e es ih =>
    rw [balance,balance,balance,ih]
    change plus (bit p e (s e ^^ t e)) _ = _
    rw [bit_sum,regroup]

theorem concat (p : Ends X E) (l r : List E) (s : Signal E) :
    balance p (l++r) s = plus (balance p l s) (balance p r s) := by
  induction l with
  | nil => simp [balance,left_zero]
  | cons e l ih =>
    funext x
    simp only [List.cons_append,balance,ih,plus,Bool.xor_assoc]

theorem no_flow (p : Ends X E) (L : List E) (s : Signal E)
    (h : ∀ e, e ∈ L → s e = false) : balance p L s = zero := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    rw [balance,h _ (.head _),bit_false,left_zero]
    exact ih (fun f m => h _ (.tail _ m))

theorem congruent (p : Ends X E) {s t : Signal E} (h : ∀ e, e ∈ L → s e = t e) :
    balance p L s = balance p L t := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    rw [balance,balance,h _ (.head _),ih (fun f m => h _ (.tail _ m))]

theorem unused {x : X} (s : Signal E) (h : ∀ e, e ∈ L → ¬meets p e x) :
    balance p L s x = false := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    have first := h e (.head _)
    have rest := ih (fun f m => h _ (.tail _ m))
    simp [meets] at first
    simp [balance,bit,plus,column,unit,rest,first]

theorem reordered {l r : List E} (e : l.Perm r) (p : Ends X E) (s : Signal E) :
    balance p l s = balance p r s := by
  induction e with
  | nil => rfl
  | cons _ _ ih => rw [balance,balance,ih]
  | swap =>
    funext x
    simp only [balance,plus]
    apply Bool.xor_left_comm
  | trans _ _ ih jh => exact ih.trans jh

theorem pulse [DecidableEq E] (p : Ends X E) (nd : L.Nodup) {e : E} (m : e ∈ L) :
    balance p L (unit e) = column p e := by
  induction L with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨none,nodup⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl | seen
    · have rest : balance p l (unit e) = zero := by
        apply no_flow
        intro y h
        have neq : y ≠ e := fun eq => none (eq ▸ h)
        simp [unit,neq]
      rw [balance,rest,right_zero,show unit e e = true by simp [unit],bit_true]
    · have neq : x ≠ e := fun eq => none (eq.symm ▸ seen)
      rw [balance,ih nodup seen,show unit e x = false by simp [unit,neq],bit_false,left_zero]

/-- Toggling each traversed edge gives exactly the endpoint parities. -/
theorem along [DecidableEq E] {a b : X} {ok : E → Prop} (p : Ends X E)
    (nd : L.Nodup) (sub : ∀ e, ok e → e ∈ L) (r : Path (links p ok) a b) :
    ∃ s, balance p L s = plus (unit a) (unit b) ∧ ∀ e, s e = true → ok e := by
  induction r with
  | nil =>
    refine ⟨zero,?_,by simp [zero]⟩
    rw [plus_self,no_flow p _ zero (fun _ _ => rfl)]
  | @step x y _ h ih =>
    obtain ⟨s,balanceEq,support⟩ := ih
    obtain ⟨e,he,edge⟩ := h
    refine ⟨plus s (unit e),?_,?_⟩
    · rw [sum,balanceEq,pulse _ nd (sub _ he),column_pair edge,combine]
    · intro f hit
      by_cases eq : f = e
      · exact eq.symm ▸ he
      · apply support
        simpa [plus,unit,eq] using hit

end Reach.Flux
