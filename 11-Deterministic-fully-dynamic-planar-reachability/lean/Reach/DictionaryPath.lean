module
public import Reach.DictionaryRead

@[expose] public section

/-! Functional path copying. The zipper stores existing tree references and the branch bits. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
namespace Tree
variable {t s : Tree X} {p : List Bool} {z : Option X} {B : Nat}

def headWith (t : Tree X) (v : Option X) := node v t.kids.1 t.kids.2

def restore (s : Tree X) (z : Bool × Tree X) :=
  if z.1 then node z.2.value (z.2.atBit false) s else node z.2.value s (z.2.atBit true)

def changeAt (t : Tree X) (v : Option X) : List Bool → Tree X
  | [] => t.headWith v
  | b::p => restore ((t.atBit b).changeAt v p) (b,t)

def set (t : Tree X) (n : Nat) (v : Option X) := t.changeAt v (digits n)

theorem head_bit (t : Tree X) (v : Option X) (b : Bool) :
    (t.headWith v).atBit b = t.atBit b := by cases b <;> rfl

theorem restore_bit (s t : Tree X) (a b : Bool) :
    (restore s (a,t)).atBit b = if a = b then s else t.atBit b := by
  cases a <;> cases b <;> rfl

theorem restore_value (s t : Tree X) (a : Bool) :
    (restore s (a,t)).value = t.value := by cases a <;> rfl

theorem read_change (t : Tree X) (v : Option X) (a b : List Bool) :
    (t.changeAt v a).getAt b = if a = b then v else t.getAt b := by
  induction a generalizing b t with
  | nil =>
    cases b with
    | nil => exact (ite_eq_left rfl).symm
    | cons c l => simp [changeAt,getAt,sub_cons,head_bit]
  | cons x p ih =>
    cases b with
    | nil =>
      simp only [changeAt,List.cons_ne_nil,ite_false]
      exact restore_value _ _ _
    | cons y q =>
      change ((restore _ (x,t)).atBit y).getAt q = _
      rw [restore_bit]
      by_cases h : x=y
      · subst y; rw [ite_eq_left rfl,ih]
        simp [getAt,sub]
      · rw [ite_eq_right h,ite_eq_right (by simp [h])]; rfl

theorem get_set (t : Tree X) (v : Option X) (i j : Nat) :
    (t.set i v).get j = if i = j then v else t.get j := by
  rw [set,get,read_change]
  by_cases h : i=j
  · subst j; simp
  · rw [ite_eq_right h,ite_eq_right (fun e => h (digits_unique e))]; rfl

def spine (t : Tree X) : List Bool → List (Bool × Tree X)
  | [] => []
  | b::l => spine (t.atBit b) l ++ [(b,t)]

theorem spine_snoc (t : Tree X) (b : Bool) (l : List Bool) :
    t.spine (l ++ [b]) = (b,t.sub l)::t.spine l := by
  induction l generalizing t with
  | nil => rfl
  | cons c l ih =>
    rw [List.cons_append,spine,spine,ih]; rfl

theorem spine_length (t : Tree X) (l : List Bool) : (t.spine l).length = l.length := by
  induction l generalizing t with
  | nil => rfl
  | cons c l ih => simp [spine,ih]

theorem unfold_change (t : Tree X) (l : List Bool) (v : Option X) :
    (t.spine l).foldl restore ((t.sub l).headWith v) = t.changeAt v l := by
  induction l generalizing t with
  | nil => rfl
  | cons c l ih =>
    rw [spine,sub_cons,List.foldl_append,ih]; rfl

end Tree

end Reach.Alg
