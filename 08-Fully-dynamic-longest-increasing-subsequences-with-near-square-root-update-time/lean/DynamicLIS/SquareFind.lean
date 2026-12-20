module

public import DynamicLIS.SquareFeed

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square
open Machine Measured

variable {K : Type} {x y z v p q e u l r a b : Value K}
  {i j k m n W t d h H : Nat} {self f g c cmp : Code}
  {xs ys zs ws vs : List K} {A B C : K}

variable [LT K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [DecidableLT K] [DecidableLE K]

def earlier :=
  Code.branch (isKey lo)
    (.branch (isKey hi) (.branch (.op .lessKey) lo hi) lo) hi

theorem earlier_ok (hw : 0<W) (a b : Option K) :
    Runs W self earlier (.pair (opt a) (opt b)) (opt (chooseMin a b)) 16 := by
  have l' : Runs W self lo (.pair (opt a) (opt b)) _ 1 := .left
  have r' : Runs W self hi (.pair (opt a) (opt b)) _ 1 := .right
  cases a with
  | none => rw [chooseMin];exact ((noKey (i:=0) l').miss r').weaken (by omega)
  | some A =>
    cases b with
    | none => exact ((someKey l' hw).hit ((noKey (i:=0) r').miss l')).weaken (by omega)
    | some B =>
      have h' : Runs W self (.op .lessKey) (.pair (.key A) (.key B))
          (.ofBool (decide (A<B))) 1 := Runs.atom .lessKey (Value.bool_word (K:=K) hw _)
      rcases casesCmp A B with he|he|he
      · rw [chooseMin,ite_eq_left (Std.le_of_lt he)]
        exact ((someKey l' hw).hit ((someKey r' hw).hit (h'.test_yes he l'))).weaken (by omega)
      · subst B
        rw [chooseMin,ite_eq_left (Std.le_refl _)]
        exact ((someKey l' hw).hit ((someKey r' hw).hit (h'.test_no (irref _) r'))).weaken (by omega)
      · rw [chooseMin,ite_eq_right ((Std.LawfulOrderLT.lt_iff _ _).mp he).2]
        exact ((someKey l' hw).hit ((someKey r' hw).hit
          (h'.test_no (Std.not_lt.mpr (Std.le_of_lt he)) r'))).weaken (by omega)

def maybeGet :=
  Code.branch (.lt hi (len lo)) (Flat.access hi) .zero

theorem maybeGet_ok (hx : MapRep W xs x) (hw : 3≤W) (i : Nat) :
    Runs W self maybeGet (.pair x (.nat i)) (opt xs[i]?) (Flat.accessCost W 1+21) := by
  have h' : Runs W self lo (.pair x (.nat i)) _ 1 := .left
  have test := Runs.right.lt (hx.size h') (by omega)
  by_cases h : i<xs.length
  · rw [List.getElem?_eq_getElem h]
    exact (test.test_yes h ((engine hw).access hx h)).weaken (by omega)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    exact (test.test_no h Runs.zero).weaken (by omega)

theorem first_match {F : K→Paid Bool} {P : Cut K} {a : Option K}
    (hs : Sorted xs) (hf : Found F xs a)
    (he : ∀ A,¬P.test A=true ↔ (F A).val=true) :
    xs[rank xs P]?=a := by
  rw [←List.head?_drop,(cut_eq hs P).2]
  have ok : ∀ A,A∈above P xs ↔ A∈xs ∧ (F A).val=true :=
    fun _ => mem_above.trans (and_congr_right fun _ => he _)
  have hh : Sorted (above P xs) := hs.filter _
  cases h : above P xs with
  | nil =>
    cases a with
    | none => rfl
    | some A =>
      have := (ok A).mpr (hf.valid _ rfl)
      simp [h] at this
  | cons A ys =>
    have hmem := (ok A).mp (by simp [h])
    obtain ⟨B,rfl,hb⟩ := triggered_iff.mp (hf.least _ hmem.1 hmem.2)
    have hx := (ok B).mpr (hf.valid _ rfl)
    rw [h] at hx hh
    rcases List.mem_cons.mp hx with h'|h'
    · rw [h'];rfl
    · exact False.elim (Std.not_lt.mpr hb ((List.pairwise_cons.mp hh).1 _ h'))

def find (cmp : Code) := Code.thenDo (.pair lo (count cmp)) maybeGet
def findCost (W t : Nat) := countCost W t+Flat.accessCost W 1+27

theorem find_ok {P : Cut K} {F : K→Paid Bool} (ht : Test W P q cmp t)
    (hx : MapRep W xs x) (hs : DynamicLIS.Fits h xs) (hw : 3≤W) (hr : Rising F)
    (he : ∀ A,¬P.test A=true ↔ (F A).val=true) :
    Runs W self (find cmp) (.pair x q) (opt (seek F h xs).val) (findCost W t) := by
  rw [←first_match hs.sorted (seek_found hr hs.sorted hs.size) he]
  exact ((Runs.left.pair (count_ok ht hx hs.sorted hw)).seq (maybeGet_ok hx hw _)).weaken
    (by unfold findCost;omega)

end DynamicLIS.Square
