module
public import Reach.JobCases

@[expose] public section

/-! The loop body must be a single finite term for all states. Each visit, including the final one, consumes its cost plus one unit. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

def signal (t : Bool × Data) := test (if t.1 then 0 else 1) 0 t.2

theorem to_test {step : I → Bool × Data} (h : Makes Γ step a) :
    Makes Γ (fun i => signal (step i)) a := by
  have k := Ext.last h.bounded
  have j := k.first.ifTrue (constant _ 0) (constant _ 1)
  apply h.letIn
  exact ((j.pair ((constant _ 0).pair k.second)).eq (g:=fun i => signal (step i)) (fun _ => rfl)).cost _

inductive Trace (Γ : Env I) (step : I → Bool × Data) (a : I → Nat) : I → Data → Nat → Prop
  | stop {i : I} {z : Data} : step i = (true,z) → Trace Γ step a i z (a i+1)
  | more {i j : I} {t : Nat} {z : Data} : step i = (false,Γ.input j) → Γ.size j = Γ.size i →
      Trace Γ step a j z t → Trace Γ step a i z (a i+1+t)

variable {step : I → Bool × Data} {p : Term}

theorem loop_bill
    (h : x ≤ bill n c i) (k : y ≤ factor n (c+1)*j)
    (r : z ≤ x+y+1) : z ≤ factor n (c+1)*(i+1+j) := by
  have a := bill_double n c i
  have b := bill_pos n c i
  unfold bill at a b h
  rw [Nat.mul_add]; omega

theorem Trace.eval {i : I} {z : Data} (body : Task Γ (fun i => signal (step i)) a p c)
    (q : Trace Γ step a i z t) :
    ∃ r, Eval (words (Γ.size i) c) (.repeat p) (Γ.input i) r z ∧
      r ≤ factor (Γ.size i) (c+1) * t := by
  induction q with
  | @stop i z h =>
    obtain ⟨r,u,k⟩ := body i
    dsimp only at u
    rw [h] at u
    have f : Eval (words (Γ.size i) c) p (Γ.input i) r (test 0 0 z) := u
    refine ⟨_,.stop f (Nat.le_refl _),?_⟩
    have w := bill_double (Γ.size i) c (a i)
    have m := bill_pos (Γ.size i) c (a i)
    unfold bill at *
    omega
  | @more i j t z h e _ ih =>
    obtain ⟨r,u,k⟩ := body i
    obtain ⟨y,v,g⟩ := ih
    dsimp only at u
    rw [h] at u
    rw [e] at v g
    have f : Eval (words (Γ.size i) c) p (Γ.input i) r (test 1 0 (Γ.input j)) := u
    exact ⟨_,.again f (by decide) v,loop_bill k g (Nat.le_refl _)⟩

theorem replay {u : J → I} {goal : J → X} {b : J → Nat} {price : J → Nat}
    (body : Makes Γ step a)
    (origin : Makes Δ (fun j => Γ.input (u j)) b)
    (scale : ∀ j, Γ.size (u j) = Δ.size j)
    (runs : ∀ j, Trace Γ step a (u j) (put (goal j)) (price j))
    (bound : Soft Δ price b) :
    Makes Δ goal b := by
  obtain ⟨p,c,body⟩ := to_test body
  obtain ⟨d,k⟩ := bound
  refine origin.follow (.repeat p) ⟨c+1+d+1,?_⟩
  intro j
  obtain ⟨t,e,v⟩ := (runs j).eval body
  rw [scale] at e v
  have a : t ≤ bill (Δ.size j) (c+1) (price j) :=
    Nat.le_trans v (Nat.mul_le_mul_left _ (Nat.le_succ _))
  exact ⟨_,e.widen (words_mono _ (by omega)),bill_nested a (k j)⟩

theorem replay_le {u : J → I} {goal : J → X} {b : J → Nat}
    (body : Makes Γ step a)
    (origin : Makes Δ (fun j => Γ.input (u j)) b)
    (scale : ∀ j, Γ.size (u j) = Δ.size j)
    (runs : ∀ j, ∃ t, Trace Γ step a (u j) (put (goal j)) t ∧ t ≤ b j + 1) :
    Makes Δ goal b := by
  obtain ⟨price,h⟩ := Classical.axiomOfChoice runs
  exact replay body origin scale (fun j => (h j).1) ⟨0,fun j => Nat.le_trans (h j).2
    (Nat.le_mul_of_pos_left _ (factor_pos ..))⟩

end Reach.Alg
