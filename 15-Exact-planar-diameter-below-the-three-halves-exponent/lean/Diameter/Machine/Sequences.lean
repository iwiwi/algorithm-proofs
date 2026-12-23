module

public import Diameter.Machine.Tests

@[expose] public section

namespace Diameter.Machine.Paid

universe w
variable {α : Type w} {A : Shape α} {x : α} {xs ys : List α}
  {k l q r i : Nat} {d e : Bill} {p u : Code} {s : Word}

theorem nil (s : Word) (A : Shape α) :
    Paid A.list [] 0 (.lit 0) s 0 0 := atom _ _ _ _ .nil

theorem cons (a : Paid A x k p s q d) (b : Paid A.list xs l u s r e) :
    Paid A.list (x::xs) (plus k l) (.op .cons p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun _ _ m n => .cons (A.up (plus.left ..) m) (A.list.up (plus.right ..) n))

theorem join (a : Paid A.list xs k p s q d) (b : Paid A.list ys l u s r e) :
    Paid A.list (xs++ys) (plus k l) (.op .join p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun _ _ m n =>
    Rows.append (A.list.up (plus.left ..) m) (A.list.up (plus.right ..) n))

theorem reverse (a : Paid A.list xs k p s q d) :
    Paid A.list xs.reverse (k+2) (.op .reverse p (.lit 0)) s q d :=
  un _ a _ _ (fun _ m => Rows.reverse (A.list.up (Nat.le_add_right ..) m))

theorem length (a : Paid A.list xs k p s q d) :
    Paid .nat xs.length (k+2) (.op .size p (.lit 0)) s q d :=
  un _ a _ _ (fun _ m => congrArg Word.number (Rows.length m))

theorem take (b : Paid .nat i l u s r e) (a : Paid A.list xs k p s q d) :
    Paid A.list (xs.take i) (plus k l) (.op .take p u) s (max q r) (d+e) := by
  apply op _ a b
  intro v w h g
  change w = Word.number i at g
  subst w
  exact Rows.take (A.list.up (plus.left ..) h) _

theorem drop (b : Paid .nat i l u s r e) (a : Paid A.list xs k p s q d) :
    Paid A.list (xs.drop i) (plus k l) (.op .drop p u) s (max q r) (d+e) := by
  apply op _ a b
  intro v w h g
  change w = Word.number i at g
  subst w
  exact Rows.drop (A.list.up (plus.left ..) h) _

theorem tail (a : Paid A.list xs k p s q d) :
    Paid A.list xs.tail (plus k 0) (.op .drop p (.lit 1)) s (max q 0) (d+0) := by
  rw [← List.drop_one]
  exact drop (number s 1) a

theorem range (a : Paid .nat i k p s q d) :
    Paid Shape.nat.list (List.range i) (k+2) (.op .range p (.lit 0)) s q d := by
  apply un _ a
  intro v m
  change v = Word.number i at m
  subst v
  exact Rows.atAll _ _ (fun _ => rfl)

theorem get (a : Paid A.list xs k p s q d) (b : Paid .nat i l u s r e)
    (h : i < xs.length) :
    Paid A xs[i] (plus k l) (.op .get p u) s (max q r) (d+e) := by
  apply op _ a b
  intro v w t g
  change w = Word.number i at g
  subst w
  exact Rows.get (A.list.up (plus.left ..) t) i h

theorem getOpt (a : Paid A.list xs k p s q d) (b : Paid .nat i l u s r e) :
    Paid A.option xs[i]? (plus k l+20) (.bind p (.bind (.enter (.op .right .env (.lit 0)) u)
      (.branch (.op .lt (.slot 0) (.op .size (.slot 1) (.lit 0)))
        (.op .pair (.lit 1) (.op .get (.slot 1) (.slot 0))) (.lit 0))))
      s (max q r) (d+e) := by
  intro guard
  obtain ⟨v,x,h⟩ := a (Bill.split guard).1
  obtain ⟨w,y,g⟩ := b (Bill.split guard).2
  change w = Word.number i at g
  subst w
  let localEnv := Word.pair (Word.number i) (.pair v s)
  have access : Runs (.enter (.op .right .env (.lit 0)) u) (.pair v s) (.number i)
      (3+time l r e+1) := .enter (.op .env .lit) y
  have cmp : Runs (.op .lt (.slot 0) (.op .size (.slot 1) (.lit 0))) localEnv
      (.bit (Decidable.decide (i < xs.length))) 6 := by
    have t : Runs (.op .lt (.slot 0) (.op .size (.slot 1) (.lit 0))) localEnv _ 6 :=
      .op .slot (.op .slot .lit)
    simpa only [localEnv,Word.atPos,Word.left,Word.right,Op.act,Word.number,
      Word.num,Rows.length h,Int.ofNat_lt] using t
  have limit : time k q d + (3+time l r e+1+(6+6+1)+1)+1 ≤
      time (plus k l+20) (max q r) (d+e) := by
    have := time.sum (k:=k) (w:=q) (d:=d) (l:=l) (q:=r) (b:=e)
    simp only [time,Bill.add,allow,Nat.add_mul] at *
    omega
  by_cases t : i < xs.length
  · rw [List.getElem?_eq_getElem t]
    have on : (Word.bit (Decidable.decide (i < xs.length))).num ≠ 0 := by simp [Word.bit,t,Word.num]
    exact ⟨_,(Runs.bind x (.bind access
      (.yes cmp on (.op .lit (.op .slot .slot))))).more limit,
        rfl,A.up (Nat.le_trans (plus.left ..) (Nat.le_add_right ..)) (Rows.get h i t)⟩
  rw [List.getElem?_eq_none (Nat.le_of_not_lt t)]
  have off : (Word.bit (Decidable.decide (i < xs.length))).num = 0 := by simp [Word.bit,t,Word.num]
  exact ⟨_,(Runs.bind x (.bind access (.no cmp off
    ((Runs.lit (i:=0)).more (show 1 ≤ 6 by decide))))).more limit,rfl⟩

variable {a : Array α}

theorem toList (p₀ : Paid A.array a k p s q d) : Paid A.list a.toList k p s q d := p₀

theorem toArray (p₀ : Paid A.list xs k p s q d) : Paid A.array xs.toArray k p s q d :=
  p₀.retag _ _ (fun v h => by
    change A.list.atGrade k xs.toArray.toList v
    rwa [List.toList_toArray])

end Diameter.Machine.Paid

namespace Diameter.Machine.Paid

universe v
variable {α : Type v} {A : Shape α} {xs : Array α} {i k l q r : Nat}
  {p u : Code} {s : Word} {d e : Bill}

theorem getArray (a : Paid A.array xs k p s q d) (b : Paid .nat i l u s r e)
    (h : i < xs.size) :
    Paid A xs[i] (plus k l) (.op .get p u) s (max q r) (d+e) := by
  have t : i < xs.toList.length := by simpa
  rw [← Array.getElem_toList t]
  exact get a.toList b t

theorem readArray (a : Paid A.array xs k p s q d) (b : Paid .nat i l u s r e) :
    Paid A.option xs[i]? (plus k l+20) (.bind p (.bind (.enter (.op .right .env (.lit 0)) u)
      (.branch (.op .lt (.slot 0) (.op .size (.slot 1) (.lit 0)))
        (.op .pair (.lit 1) (.op .get (.slot 1) (.slot 0))) (.lit 0))))
      s (max q r) (d+e) := by
  rw [← Array.getElem?_toList (xs:=xs)]
  exact getOpt a.toList b

end Diameter.Machine.Paid
