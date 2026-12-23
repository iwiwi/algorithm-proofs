module

public import Diameter.Machine.Rows

@[expose] public section

/-!
# Compositional execution bounds

For a finite expression we can use the same upper bound on work at
each of a fixed number of subexpressions. Recursive calls have an
additional additive account, to which this rule never applies.
-/

namespace Diameter.Machine

universe u v w

def plus (i j : Nat) := i+j+2

theorem plus.left (i j) : i ≤ plus i j := by unfold plus; omega
theorem plus.right (i j) : j ≤ plus i j := by unfold plus; omega

/-- A recursive call may use the induction hypothesis only at smaller
    work. A bill stores this test together with the reserved time.
    On an actual closed run the extra account is empty. -/
structure Bill where
  cash : Nat
  mass : Nat
  active : Bool

def emptyBill : Bill := ⟨0,0,true⟩
instance : OfNat Bill 0 := ⟨emptyBill⟩
instance : Add Bill := ⟨fun a b => ⟨a.cash+b.cash,a.mass+b.mass,a.active && b.active⟩⟩
@[simp] theorem Bill.zero : (0 : Bill).cash = 0 := rfl
@[simp] theorem Bill.add (a b : Bill) : (a+b).cash = a.cash+b.cash := rfl
@[simp] theorem Bill.right (a : Bill) : a+0 = a := by
  rcases a with ⟨m,n,c⟩
  cases c <;> rfl
@[simp] theorem Bill.left (a : Bill) : 0+a = a := by
  rcases a with ⟨m,n,c⟩
  change Bill.mk (0+m) (0+n) (true && c) = _
  simp
theorem Bill.zeroPlus {a b : Bill} (x : a = 0) (y : b = 0) : a + b = 0 := by rw [x,y,Bill.right]
theorem Bill.zeroSwitch (P : Prop) (D : Decidable P) (a : P → Bill) (b : ¬P → Bill)
    (x : ∀ h, a h = 0) (y : ∀ h, b h = 0) : @dite Bill P D a b = 0 := by
  cases D with
  | isTrue h => exact x h
  | isFalse h => exact y h
theorem Bill.split {a b : Bill} (m : (a+b).active = true) :
    a.active = true ∧ b.active = true := Bool.and_eq_true _ _ |>.mp m
def earlier (amount limit : Nat) := decide (amount < limit)

@[simp] theorem earlier_true (amount limit : Nat) :
    earlier amount limit = true ↔ amount < limit := by simp [earlier]

def reserve (unit limit amount : Nat) : Bill := ⟨unit*amount,amount,earlier amount limit⟩

def time (k q : Nat) (d : Bill) := allow k q + d.cash

theorem time.up {k q K Q : Nat} {d : Bill} (a : k ≤ K) (b : q ≤ Q) :
    time k q d ≤ time K Q d := Nat.add_le_add_right (allow.up a b) _

theorem time.sum {k w l q : Nat} {d b : Bill} :
    time k w d + time l q b + 1 ≤ time (plus k l) (max w q) (d+b) := by
  have h := allow.up (Nat.le_refl k) (Nat.le_max_left w q)
  have g := allow.up (Nat.le_refl l) (Nat.le_max_right w q)
  simp only [time,Bill.add,allow,plus,Nat.add_mul] at *
  omega

theorem time.unary {k w : Nat} {d : Bill} : time k w d + 1 + 1 ≤ time (k+2) w d := by
  simp only [time,allow,Nat.add_mul]
  omega

def Paid {α : Type u} (A : Shape α) (x : α) (k : Nat) (p : Code) (s : Word) (q : Nat) (d : Bill) :=
  d.active = true → Done p s (A.atGrade k x) (time k q d)

namespace Paid

variable {α : Type u} {β : Type v} {γ : Type w}
  {A : Shape α} {B : Shape β} {C : Shape γ} {x : α} {y : β} {z : γ}
  {i j k l t a b q r : Nat} {d e : Bill} {p u v : Code} {s : Word}

theorem up (h : Paid A x k p s q d) (i : k ≤ l) (j : q ≤ r) :
    Paid A x l p s r d := fun z =>
  (Done.map (h z) (fun _ => A.up i)).more (time.up i j)

theorem retag (h : Paid A x k p s q d)
    (B : Shape β) (y : β) (g : ∀ v, A.atGrade k x v → B.atGrade k y v) :
    Paid B y k p s q d := fun z => Done.map (h z) g

theorem atom (A : Shape α) (x : α) (i : Int) (s : Word) (h : A.atGrade 0 x (.int i)) :
    Paid A x 0 (.lit i) s 0 0 := fun _ => Done.lit i h

theorem slot (A : Shape α) (x : α) (k : Nat) (s : Word) (i : Nat) (h : A.atGrade k x (s.atPos i)) :
    Paid A x (k+i) (.slot i) s 0 0 :=
  fun _ => (Done.slot i (A.up (Nat.le_add_right k i) h)).more (by simp [time,allow])

theorem bind (a : Paid A x k p s q d) (B : Shape β) (y : β)
    (f : ∀ v, A.atGrade k x v → Paid B y l u (.pair v s) r e) :
    Paid B y (plus k l) (.bind p u) s (max q r) (d+e) := by
  intro z
  exact ((Done.bind (a (Bill.split z).1) (fun v t => f v t (Bill.split z).2)).map (fun _ => B.up (plus.right k l))).more time.sum

theorem op (o : Op) (a : Paid A x k p s q d) (b : Paid B y l u s r e) (C : Shape γ) (z : γ)
    (h : ∀ v w, A.atGrade k x v → B.atGrade l y w → C.atGrade (plus k l) z (o.act v w)) :
    Paid C z (plus k l) (.op o p u) s (max q r) (d+e) :=
  fun t => (Done.op o (a (Bill.split t).1) (b (Bill.split t).2) h).more time.sum

theorem un (o : Op) (a : Paid A x k p s q d) (B : Shape β) (y : β)
    (h : ∀ v, A.atGrade k x v → B.atGrade (k+2) y (o.act v (.int 0))) :
    Paid B y (k+2) (.op o p (.lit 0)) s q d :=
  fun t => (Done.unary o (a t) h).more time.unary

theorem pair (a : Paid A x k p s q d) (b : Paid B y l u s r e) :
    Paid (A.prod B) (x,y) (plus k l) (.op .pair p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun _ _ m n => ⟨A.up (plus.left ..) m,B.up (plus.right ..) n⟩)

theorem first {x : α × β} (a : Paid (A.prod B) x k p s q d) :
    Paid A x.1 (k+2) (.op .left p (.lit 0)) s q d :=
  un _ a _ _ (fun _ h => A.up (Nat.le_add_right ..) h.1)

theorem second {x : α × β} (a : Paid (A.prod B) x k p s q d) :
    Paid B x.2 (k+2) (.op .right p (.lit 0)) s q d :=
  un _ a _ _ (fun _ h => B.up (Nat.le_add_right ..) h.2)

theorem enter (h : Paid A x k p s q d) (B : Shape β) (y : β)
    (f : ∀ v, A.atGrade k x v → Paid B y l u v r e) :
    Paid B y (plus k l) (.enter p u) s (max q r) (d+e) := by
  intro z
  obtain ⟨v,m,g⟩ := h (Bill.split z).1
  obtain ⟨w,n,t⟩ := f v g (Bill.split z).2
  exact ⟨_,(Runs.enter m n).more time.sum,B.up (plus.right ..) t⟩

theorem make {T : α → Type v} (A : Shape α) (S : ∀ x, Shape (T x)) (fee : ∀ x, T x → Nat)
    (f : ∀ x, T x) (k : Nat) (p : Code) (s : Word)
    (h : ∀ x v, A.atGrade 0 x v →
      Paid (S x) (f x) k p (.pair v (.pair (.proc p s) s)) (fee x (f x)) 0) :
    Paid (A.arrow S fee) f k (.close p) s 0 0 := by
  intro _
  apply Done.more (a:=1)
  · apply Done.close
    intro x v m
    exact ⟨_,_,rfl,h x v m rfl⟩
  simp [time,allow]

theorem use {T : α → Type v} {S : ∀ x, Shape (T x)} {fee : ∀ x, T x → Nat}
    {f : ∀ x, T x}
    (h : Paid (A.arrow S fee) f k p s q d) (a : Paid A x l u s r e)
    (pure : ∀ v, A.atGrade l x v → A.atGrade 0 x v) :
    Paid (S x) (f x) (plus (plus k l) k) (.apply p u) s
      (max (max q r) (fee x (f x))) (d+e) := by
  intro z
  have t := Done.apply (h (Bill.split z).1) (a (Bill.split z).2) (fun _ v m n => m x v (pure v n))
  apply Done.more (Done.map t (fun _ => (S x).up (plus.right ..)))
  have m := time.sum (k:=k) (w:=q) (d:=d) (l:=l) (q:=r) (b:=e)
  have n := time.sum (k:=plus k l) (w:=max q r) (d:=d+e) (l:=k) (q:=fee x (f x)) (b:=0)
  simp only [time,Bill.add,Bill.zero,Nat.add_zero] at *
  omega

end Paid
end Diameter.Machine
