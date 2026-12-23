module

public import Diameter.Machine.SequenceLoop
public meta import Diameter.Machine.Emit

@[expose] public section

open Diameter Diameter.Machine Planar.QCircuit

set_option maxHeartbeats 2000000

namespace Diameter.Machine

universe u v
variable {X : Type u} {Y : Type v} {A : Shape X} {B : Shape Y} {k l q : Nat}
  {p body : Code} {s : Word} {d : Bill} {xs : List X}

@[simp] theorem mapFree (xs : List X) : mapFee xs (fun _ => 0) = xs.length := by
  simp [mapFee,sumOf_fixed]

theorem flatToMap (xs : List X) (f : X → Y) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs <;> simp_all

theorem flatToFilter (xs : List X) (f : X → Option Y) :
    xs.flatMap (fun x => (f x).toList) = xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,ih,List.filterMap_cons]
    cases f x <;> simp

def singleton (p : Code) := Code.op .cons p (.lit 0)
def toSeq (p : Code) := Code.bind p
  (.branch (.op .left (.slot 0) (.lit 0)) (singleton (.op .right (.slot 0) (.lit 0))) (.lit 0))

theorem wrapOption {x : Option X} (a : Paid A.option x k p s q 0) :
    Paid A.list x.toList (k+12) (toSeq p) s q 0 := by
  intro _
  obtain ⟨v,r,h⟩ := a rfl
  have limit : time k q 0+(3+5+1)+1 ≤ time (k+12) q 0 := by
    simp only [time,allow,Nat.add_mul]
    omega
  cases x with
  | none =>
    have m : (Op.left.act ((Word.pair v s).atPos 0) (.int 0)).num = 0 := by
      change v.left.num = 0
      rw [show v.left = Word.number 0 from h]; rfl
    exact ⟨_,(Runs.bind r (.no (.op .slot .lit) m
      ((Runs.lit (i:=0)).more (show 1 ≤ 5 by decide)))).more limit,.nil⟩
  | some x =>
    have m : (Op.left.act ((Word.pair v s).atPos 0) (.int 0)).num ≠ 0 := by
      change v.left.num ≠ 0
      rw [h.1]; decide
    exact ⟨_,(Runs.bind r (.yes (.op .slot .lit) m
      (.op (.op .slot .lit) .lit))).more limit,
        .cons (A.up (Nat.le_add_right ..) h.2) .nil⟩

theorem Paid.map (a : Paid A.list xs k p s q d) (B : Shape Y)
    (f : X → Y) (m : X → Nat) (l : Nat) (body : Code)
    (g : OnItem A B k f m l body s) :
    Paid B.list (xs.map f) (mapRate k (plus l 0)) (across p (singleton body)) s
      (max q (mapFee xs m)) d := by
  rw [← flatToMap]
  apply a.flat
  intro x v h self
  simpa only [Nat.max_zero,Bill.right,singleton] using
    Paid.cons (g x v h self) (Paid.nil _ B)

theorem Paid.filterMap (a : Paid A.list xs k p s q d) (B : Shape Y)
    (f : X → Option Y) (m : X → Nat) (l : Nat) (body : Code)
    (g : OnItem A B.option k f m l body s) :
    Paid B.list (xs.filterMap f) (mapRate k (l+12)) (across p (toSeq body)) s
      (max q (mapFee xs m)) d := by
  rw [← flatToFilter]
  apply a.flat
  intro x v h self
  exact wrapOption (g x v h self)

def select (p : Code) := Code.branch p (singleton (.slot 0)) (.lit 0)

theorem flatToTest (xs : List X) (f : X → Bool) :
    xs.flatMap (fun x => if f x then [x] else []) = xs.filter f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,ih,List.filter_cons]
    split <;> simp

theorem Paid.filter (a : Paid A.list xs k p s q d) (f : X → Bool)
    (m : X → Nat) (l : Nat) (body : Code)
    (g : OnItem A Shape.bool k f m l body s) :
    Paid A.list (xs.filter f) (mapRate k (l+k+5)) (across p (select body)) s
      (max q (mapFee xs m)) d := by
  rw [← flatToTest]
  apply a.flat
  intro x v h self _
  obtain ⟨b,r,t⟩ := g x v h self rfl
  change b = Word.bit (f x) at t
  subst b
  have limit : time l (m x) 0 + 3+1 ≤ time (l+k+5) (m x) 0 := by
    simp only [time,allow,Nat.add_mul]
    omega
  dsimp only
  split
  next e =>
    have on : (Word.bit (f x)).num ≠ 0 := by simp [e,Word.bit,Word.num]
    exact ⟨_,(Runs.yes r on (.op .slot .lit)).more limit,
      .cons (A.up (by omega) h) .nil⟩
  next e =>
    have off : (Word.bit (f x)).num = 0 := by simp [e,Word.bit,Word.num]
    exact ⟨_,(Runs.no r off ((Runs.lit (i:=0)).more (show 1 ≤ 3 by decide))).more limit,.nil⟩

end Diameter.Machine
