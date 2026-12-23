module

public import Diameter.Machine.Eliminate

@[expose] public section

/-!
# Recursive calls with a strictly decreasing work measure

An induction hypothesis may be used only on strictly smaller
invocations. The sum of their measures must leave room for all the
ordinary work of the frame. No recursion depth multiplies the charge.
-/

namespace Diameter.Machine

abbrev Task := Word → (Word → Prop) → Nat → Prop
abbrev Contract := Task → Prop

def Tracked (Q : Contract) (s : Word) (P : Word → Prop) (w : Nat) :=
  ∀ R, Q R → R s P w

def Uniform (Q : Contract) := ∀ R : Task, (∀ s P w, Tracked Q s P w → R s P w) → Q R

def Earlier (Q : Contract) (f : Word) (U limit : Nat) :=
  Q (fun s P w => w < limit → Calls f s P (U*w))

def Frame (p : Code) (s : Word) (P : Word → Prop) (amount : Nat) :=
  ∃ t, Done p s P t ∧ t+5 ≤ amount

def Step (Q : Contract) (p : Code) (U : Nat) :=
  Q (fun s P w => ∀ f, Earlier Q f U w → Frame p (.pair f s) P (U*w))

def prologue (p : Code) := Code.enter (.op .pair (.slot 1) (.slot 0)) p

def cycleCode (p : Code) := Code.apply (.close (prologue p)) .env

def charge (k : Nat) := 2*(k+1)+5

@[simp] theorem Bill.free : (0 : Bill).active = true := rfl
@[simp] theorem Bill.empty : (0 : Bill).mass = 0 := rfl
@[simp] theorem Bill.active_add (a b : Bill) :
    (a+b).active = true ↔ a.active = true ∧ b.active = true := iff_of_eq (Bool.and_eq_true ..)
@[simp] theorem Bill.mass_add (a b : Bill) : (a+b).mass = a.mass+b.mass := rfl

def Safe (n q : Nat) (d : Bill) (U : Nat) :=
  d.active = true ∧ d.mass < n ∧ q+d.mass ≤ n ∧ d.cash = U*d.mass

universe u v
variable {Q : Contract} {p : Code} {s : Word} {P : Word → Prop} {w U : Nat}
  {α : Type u} {A : Shape α} {x : α} {k q : Nat} {d : Bill}

theorem activation (pos : Uniform Q) (step : Step Q p U)
    (h : Tracked Q s P w) (e : Word) :
    Calls (.proc (prologue p) e) s P (U*w) := by
  induction w using Nat.strongRecOn generalizing s P with
  | ind w ih =>
    let f := Word.proc (prologue p) e
    have hyp : Earlier Q f U w := pos _ fun v R m h t => ih m t h
    obtain ⟨t,g,c⟩ := h _ step f hyp
    obtain ⟨y,r,yes⟩ := g
    refine ⟨_,_,rfl,y,?_,yes⟩
    exact (Runs.enter (.op .slot .slot) r).more (by omega)

theorem recursive (Q : Contract) (p : Code) (U : Nat) (pos : Uniform Q) (step : Step Q p U)
    (s : Word) (A : Shape α) (x : α) (w : Nat)
    (h : Tracked Q s (A.atGrade 0 x) w) :
    Paid A x (U+3) (cycleCode p) s w 0 := by
  intro _
  have a := activation pos step h s
  obtain ⟨_,_,eq,y,g,t⟩ := a
  cases eq
  refine ⟨_,(Runs.apply .close .env g).more ?_,A.up (Nat.zero_le _) t⟩
  simp only [time,allow,Bill.zero,Nat.add_mul,Nat.mul_add]
  omega

theorem Safe.bound (h : Safe w q d (charge k)) :
    time k q d + 5 ≤ charge k * w := by
  obtain ⟨_,m,n,e⟩ := h
  have a : q+1 ≤ 2*(w-d.mass) := by omega
  have b := Nat.mul_le_mul_left (k+1) a
  rw [← Nat.mul_assoc,Nat.mul_comm (k+1) 2] at b
  have c : 5*1 ≤ 5*(w-d.mass) := Nat.mul_le_mul_left 5 (by omega)
  have z := Nat.mul_sub (charge k) w d.mass
  rw [time,allow,e]
  have enough : (k+1)*(q+1)+5 ≤ charge k*(w-d.mass) := by
    rw [charge,Nat.add_mul _ 5]
    exact Nat.add_le_add b c
  omega

theorem Paid.frame (a : Paid A x k p s q d) (w : Nat) (h : Safe w q d (charge k))
    (pure : ∀ v, A.atGrade k x v → A.atGrade 0 x v) :
    Frame p s (A.atGrade 0 x) (charge k*w) :=
  ⟨_,Done.map (a h.1) pure,h.bound⟩

theorem Paid.fixed (A : Shape α) (x : α) (k : Nat) (s : Word) (i : Nat)
    (h : A.atGrade k x (s.atPos i)) :
    Paid (A.frozen k) x i (.slot i) s 0 0 :=
  fun _ => (Done.slot i h).more (by simp [time,allow])

theorem Paid.recall {β : Type v} (a : Paid A x k p s q d) (i : Nat) (B : Shape β) (y : β)
    (U limit amount : Nat)
    (h : ∀ v, A.atGrade k x v → amount < limit →
      Calls (s.atPos i) v (B.atGrade 0 y) (U*amount)) :
    Paid B y (k+i+2) (.apply (.slot i) p) s q (d+reserve U limit amount) := by
  intro z
  have cap : amount < limit := of_decide_eq_true (Bill.split z).2
  have g : Done (.slot i) s (fun v => v = s.atPos i) (i+1) := Done.slot _ rfl
  have t := Done.apply g (a (Bill.split z).1) (R:=B.atGrade 0 y) (c:=U*amount) (by
    rintro _ v rfl m
    exact h v m cap)
  apply Done.more (Done.map t (fun _ => B.up (Nat.zero_le _)))
  simp only [time,Bill.add,reserve,allow,Nat.add_mul,Nat.mul_add]
  omega

end Diameter.Machine
