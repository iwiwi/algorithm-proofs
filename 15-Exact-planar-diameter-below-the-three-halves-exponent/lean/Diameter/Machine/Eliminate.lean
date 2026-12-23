module

public import Diameter.Machine.Data

@[expose] public section

namespace Diameter.Machine

universe u v

def Arm (arms : List Code) (tag : Nat) (s : Word) {β : Type v} (B : Shape β) (x : β)
    (k q : Nat) (d : Bill) := ∃ p, arms[tag]? = some p ∧ Paid B x k p s q d

variable {α : Type u} {β : Type v} {A : Shape α} {B : Shape β} {x : α} {y : β}
  {s : Word} {p : Code} {k l q : Nat} {d : Bill}

theorem arm (arms : List Code) (i : Nat) (tag : Nat) (r : tag = i)
    (a : Paid A x k p s q d) (l : Nat) (m : k ≤ l) (entry : arms[i]? = some p) :
    Arm arms tag s A x l q d :=
  ⟨_,r.symm ▸ entry,a.up m (Nat.le_refl _)⟩

theorem Paid.choose (a : Paid A x k p s q d) (t : Kind) (arms : List Code)
    (T : α → Type v) (B : ∀ z, Shape (T z)) (f : ∀ z, T z) (m : α → Nat) (n : α → Bill) (l : Nat)
    (h : ∀ z, x = z → ∀ v, A.atGrade k z v →
      Arm arms (t.opening v).1 (.pair (t.opening v).2 s) (B z) (f z) l (m z) (n z)) :
    Paid (B x) (f x) (plus k l+arms.length) (.cases t p arms) s (max q (m x)) (d+n x) := by
  intro z
  obtain ⟨v,g,e⟩ := a (Bill.split z).1
  obtain ⟨b,atKey,t⟩ := h x rfl v e
  obtain ⟨y,w,c⟩ := t (Bill.split z).2
  refine ⟨_,(Runs.cases g atKey w).more ?_,(B x).up (Nat.le_trans (plus.right ..)
    (Nat.le_add_right ..)) c⟩
  have a := time.sum (k:=k) (w:=q) (d:=d) (l:=l) (q:=m x) (b:=n x)
  simp only [time,Bill.add,allow,Nat.add_mul,Nat.mul_add] at *
  omega

theorem Paid.coordinate (A : Shape α) (x : α) (k : Nat) (s : Word) (i j : Nat)
    (h : A.atGrade k x ((s.atPos i).atPos j)) :
    Paid A x (k+i+j+2) (.enter (.slot i) (.slot j)) s 0 0 :=
  fun _ => ⟨_,(Runs.enter .slot .slot).more (by simp [time,allow];omega),
    A.up (by omega) h⟩

namespace Split

variable {v : Word}

theorem nil (h : A.list.atGrade k [] v) :
    (Kind.list.opening v).1 = 0 ∧ True := by
  have e : v.list = [] := List.eq_nil_of_length_eq_zero (Rows.length h)
  simp [Kind.opening,e]

theorem cons {xs : List α} (h : A.list.atGrade k (x::xs) v) :
    (Kind.list.opening v).1 = 1 ∧
    A.atGrade k x ((Kind.list.opening v).2.atPos 0) ∧
    A.list.atGrade k xs ((Kind.list.opening v).2.atPos 1) ∧ True := by
  have e := Rows.head h
  have t := Rows.tail h
  have r := Rows.length h
  cases eq : v.list with
  | nil => simp [eq] at r
  | cons a l =>
    simp only [eq] at t e
    simp only [Kind.opening,eq,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,
      Word.atPos,Word.left,Word.right,List.headD_cons,List.tail_cons]
    exact ⟨trivial,e,t,trivial⟩

theorem zero (h : Shape.nat.atGrade k 0 v) : (Kind.nat.opening v).1 = 0 ∧ True := by
  rw [show v = Word.number 0 from h]
  exact ⟨rfl,trivial⟩

theorem succ {i : Nat} (h : Shape.nat.atGrade k (i+1) v) :
    (Kind.nat.opening v).1 = 1 ∧ Shape.nat.atGrade k i ((Kind.nat.opening v).2.atPos 0) ∧ True := by
  rw [show v = Word.number (i+1) from h]
  exact ⟨rfl,rfl,trivial⟩

theorem falseCase (h : Shape.bool.atGrade k false v) : (Kind.bit.opening v).1 = 0 ∧ True := by
  rw [show v = Word.bit false from h]
  exact ⟨rfl,trivial⟩

theorem trueCase (h : Shape.bool.atGrade k true v) : (Kind.bit.opening v).1 = 1 ∧ True := by
  rw [show v = Word.bit true from h]
  exact ⟨rfl,trivial⟩

theorem noneCase (h : A.option.atGrade k none v) :
    (Kind.option.opening v).1 = 0 ∧ True := by
  refine ⟨?_,trivial⟩
  change v.left.nat = 0
  rw [show v.left = Word.number 0 from h]
  rfl

theorem someCase (h : A.option.atGrade k (some x) v) :
    (Kind.option.opening v).1 = 1 ∧ A.atGrade k x ((Kind.option.opening v).2.atPos 0) ∧ True :=
  ⟨congrArg Word.nat h.1,h.2,trivial⟩

theorem inl (h : (A.sum B).atGrade k (.inl x) v) :
    (Kind.sum.opening v).1 = 0 ∧ A.atGrade k x ((Kind.sum.opening v).2.atPos 0) ∧ True :=
  ⟨congrArg Word.nat h.1,h.2,trivial⟩

theorem inr (h : (A.sum B).atGrade k (.inr y) v) :
    (Kind.sum.opening v).1 = 1 ∧ B.atGrade k y ((Kind.sum.opening v).2.atPos 0) ∧ True :=
  ⟨congrArg Word.nat h.1,h.2,trivial⟩

theorem pair (h : (A.prod B).atGrade k (x,y) v) :
    (Kind.prod.opening v).1 = 0 ∧ A.atGrade k x ((Kind.prod.opening v).2.atPos 0) ∧
    B.atGrade k y ((Kind.prod.opening v).2.atPos 1) ∧ True :=
  ⟨rfl,h.1,h.2,trivial⟩

theorem nonneg {i : Nat} (h : Shape.int.atGrade k (.ofNat i) v) :
    (Kind.int.opening v).1 = 0 ∧ Shape.nat.atGrade k i ((Kind.int.opening v).2.atPos 0) ∧ True := by
  rw [show v = .int (.ofNat i) from h]
  simp [Kind.opening,Word.num,Word.atPos,Word.left,show ¬ (i : Int) < 0 by omega]
  rfl

theorem negative {i : Nat} (h : Shape.int.atGrade k (.negSucc i) v) :
    (Kind.int.opening v).1 = 1 ∧ Shape.nat.atGrade k i ((Kind.int.opening v).2.atPos 0) ∧ True := by
  rw [show v = .int (.negSucc i) from h]
  simp [Kind.opening,Word.num,Word.atPos,Word.left]
  rfl

end Split
end Diameter.Machine
