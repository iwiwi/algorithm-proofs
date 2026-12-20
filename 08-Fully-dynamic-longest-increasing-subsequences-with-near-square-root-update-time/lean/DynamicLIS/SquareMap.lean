module

public import DynamicLIS.FlatEdits
public import DynamicLIS.Block

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square
open Machine Measured

variable {K : Type} {x y z v p q e u l r a b : Value K}
  {i j k m n W t d h H : Nat} {self f g c cmp : Code}
  {xs ys zs ws vs : List K} {A B C : K}

def opt : Option K → Value K
  | none => .nat 0
  | some x => .key x

def mapTable (K : Type) : Flat.Table K K :=
  ⟨Value.key, fun xs => opt xs.getLast?,rfl⟩

abbrev MapRep (W : Nat) (xs : List K) (x : Value K) := Flat.Ready (mapTable K) W xs x
def vacant (K : Type) := Flat.vacant (mapTable K)

theorem nil (W : Nat) (K : Type) : MapRep W [] (vacant K) := Flat.Ready.nil _ _

variable [LT K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [DecidableLT K] [DecidableLE K]

theorem decompLast (hn : xs≠[]) : ∃ ys a,xs=ys++[a] :=
  ⟨_,_,(List.dropLast_concat_getLast hn).symm⟩

theorem engine (hw : 3≤W) : Flat.Engine (mapTable K) W hi .copy 1 := by
  refine ⟨⟨hw,?_⟩,Runs.copy⟩
  intro xs ys caller _ hy _ _
  have hn : ys≠[] := by intro he;rw [he] at hy;contradiction
  change Runs W caller hi (.pair (opt xs.getLast?) (opt ys.getLast?)) (opt (xs++ys).getLast?) 1
  obtain ⟨u,A,rfl⟩ := decompLast hn
  simp only [List.getLast?_append,List.getLast?_singleton,Option.or]
  exact Runs.right

theorem lastFacts (hs : Sorted xs) (hp : 0<xs.length) :
    ∃ a, (mapTable K).measure xs=.key a ∧ a∈xs ∧ ∀ b∈xs,b≤a := by
  have hn : xs≠[] := by intro he;rw [he] at hp;contradiction
  obtain ⟨ys,a,rfl⟩ := decompLast hn
  refine ⟨a,?_,by simp,?_⟩
  · simp [mapTable,opt]
  · intro b hb
    rcases List.mem_append.mp hb with h|h
    · exact Std.le_of_lt (sep_append hs _ h _ (by simp))
    · rw [List.mem_singleton.mp h]
      exact Std.le_refl _

def Test (W : Nat) (p : Cut K) (q : Value K) (f : Code) (t : Nat) :=
  ∀ {a : K} {caller : Code},Runs W caller f (.pair q (.key a)) (.ofBool (p.test a)) t

def descend (cmp : Code) :=
  let ask := fun a => Code.thenDo (.pair hi (Measured.agg a)) cmp
  let rec' := fun a => Code.thenDo (.pair a hi) .again
  let left := lc lo
  Code.branch (.eq (wt lo) .zero) .zero
    (.branch (.eq (wt lo) .one) (ask lo)
      (.branch (ask left) (.sum (len left) (rec' (rc lo))) (rec' left)))

def count (cmp : Code) := Code.fix (descend cmp)
def countCost (W t : Nat) := (3*logFactor W)*(t+120)+1

theorem rank_fork (hp : Cut K) (hs : Sorted (xs++ys)) (ha : A∈xs)
    (ht : ∀ b∈xs,b≤A) :
    rank (xs++ys) hp =
      if hp.test A then xs.length+rank ys hp else rank xs hp := by
  rw [rank_append]
  split
  · rename_i hh
    rw [rank_of_all (fun x hx => hp.down_le (ht x hx) hh)]
  · rename_i hh
    rw [rank_zero (t:=ys) (fun x hx hm => hh (hp.down (sep_append hs _ ha _ hx) hm)),Nat.add_zero]

end DynamicLIS.Square
