module

public import Interval.CensusFrames

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

open Format (Field)
open Storage (Banks Sees)

def treeAt : Field τ → Option (Tree τ)
  | .spatial t => some t
  | _ => none

def slotAt : Field τ → Option (Slots τ)
  | .slots s => some s
  | _ => none

def Contains (b : Banks τ) (x : View τ) (fs : List (Field τ)) :=
  fs.filterMap treeAt = x.forest ∧ fs.filterMap slotAt = roots x.roles ∧
  ∀ h, .bank h ∈ fs → Sees b h

/-- A nonempty borrowed path has to be a suffix of a path
present as an owned field in this very configuration. -/
def Loan (fs : List (Field τ)) (p : Path) :=
  p = [] ∨ ∃ q, .path true q ∈ fs ∧ p <:+ q

def Paid (fs : List (Field τ)) := ∀ p, .path false p ∈ fs → Loan fs p

def Paths (borrowed owned : Path) (fs : List (Field τ)) :=
  (∀ p, .path false p ∈ fs → p = borrowed) ∧
    (owned = [] ∨ .path true owned ∈ fs)

variable {a d : Port} {b : Banks τ} {x y : View τ} {fs gs : List (Field τ)} {p : Path}

theorem Contains.add (h : Contains b x fs) (g : Contains b y gs) :
    Contains b (x.plus y) (fs++gs) := by
  simp only [Contains,View.plus,List.filterMap_append,h.1,g.1,h.2.1,g.2.1,
    roots,List.flatMap_append]
  refine ⟨trivial,trivial,?_⟩
  intro m e
  exact (List.mem_append.mp e).elim (h.2.2 m) (g.2.2 m)

theorem Loan.more (l : Loan fs p) (sub : fs ⊆ gs) : Loan gs p := by
  rcases l with h|⟨q,f,t⟩
  · exact .inl h
  · exact .inr ⟨q,sub f,t⟩

theorem borrow {u v : Path} (ex : Paths u v fs) (paid : Paid gs)
    (loan : Loan gs u) : Paid (fs++gs) := by
  intro z mem
  have sub : gs ⊆ fs++gs := fun _ m => List.mem_append.mpr (.inr m)
  rcases List.mem_append.mp mem with f|g
  · rw [ex.1 z f]
    exact loan.more sub
  · exact (paid z g).more sub

theorem live {h : Heap τ} (e : h = b.live) : Sees b h := e.symm ▸ Storage.sees_live b

theorem roots_mid (r : Bool) (s : Slots τ) : root (middle r s) = [s] := by
  cases r <;> rfl

macro "census_contains" : tactic => `(tactic| (
  simp only [Contains,Paths,View.forest,View.roles,roots,List.flatMap_cons,
    List.flatMap_nil,List.filterMap_cons,List.filterMap_nil,slotAt,treeAt,blank,root,
    ↓roots_mid,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
    Field.path.injEq,Field.bank.injEq,reduceCtorEq,Option.toList,
    List.append_nil,or_false,or_true,true_or,false_or,true_and,false_and,
    forall_const,forall_eq,imp_false,implies_true,and_true,and_self]
  all_goals first
    | exact True.intro
    | assumption
    | exact live (by assumption)
    | exact live (And.left (by assumption))
    | grind [live]
))

theorem ret_visible (a : Port) (v : Payload τ a) (ok : Storage.valueOK b a v) :
    Contains b (result (τ:=τ) a v) ((resultFields (τ:=τ) (a:=a) v).filter track) ∧
      Paid ((resultFields (τ:=τ) (a:=a) v).filter track) := by
  rw [result_tags]
  cases a <;> simp only [Storage.valueOK,resultTags,result,Paid] at * <;> census_contains

end Census
end Engine
end Interval.Live
