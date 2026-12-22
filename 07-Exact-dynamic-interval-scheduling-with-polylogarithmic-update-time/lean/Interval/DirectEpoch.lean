module

public import Interval.ProofTimes

@[expose] public section

/-!
Keep the entire epoch in one arena. Rebuild after n changes or when
the charged allocation count reaches the collection threshold. Include
both copies in the peak on that edit. Costs here are blocks.
-/
namespace Interval.Direct

variable {τ : Domain}

structure Store (τ : Domain) where
  core : Core τ
  age : Nat
  used : Nat

def capacity (w : Params) := 4096*scale w.w w.n

def openStore (w : Params) (xs : Pool τ.T) : Result (Store τ) :=
  let u := beginEpoch w xs
  ⟨⟨u.core,0,u.work⟩,report u.core.frames,u.work,u.work⟩

def advance (w : Params) (s : Store τ) (e : Edit τ.T) : Result (Store τ) :=
  let u := stage w s.core e
  let used := s.used+u.work
  if s.age+1 < w.n ∧ used < capacity w then
    ⟨⟨u.core,s.age+1,used⟩,report u.core.frames,u.work,used⟩
  else
    let b := reset w u.core
    ⟨⟨b.core,0,b.work⟩,report b.core.frames,u.work+b.work,used+b.work⟩

def charge (w : Params) (age used money : Nat) :=
  2*money + used + 8192*(w.w+1)*age

structure Invariant (w : Params) (s : Store τ) (xs : Pool τ.T)
    (es : List (Edit τ.T)) (reserve : Nat) : Prop where
  young : s.age < w.n
  small : s.used < capacity w
  ledger : ∃ X money, World w X ∧ Covers w X s.age es ∧
    Active w X s.age s.core xs money ∧ reserve = charge w s.age s.used money

variable {X : Times τ} {w : Params} {s : Store τ} {xs : Pool τ.T} {e : Edit τ.T}
  {es : List (Edit τ.T)} {credit : Nat}

theorem scale_pos (d n : Nat) : 0 < scale d n :=
  Nat.lt_of_lt_of_le (Nat.succ_pos _) (show d+1 ≤ scale d n from (Fast.scale_le ..).1)

theorem openStore_ok (live : Valid w.n xs) (es : List (Edit τ.T)) :
    let r := openStore w xs
    MaximumPacking xs r.answer ∧ r.peak ≤ 16384*scale w.w w.n ∧
    ∃ c, Invariant w r.state xs es c ∧ r.work+c ≤ 2048*scale w.w xs.length := by
  obtain ⟨X,world,seen,plan⟩ := epoch_world live es
  obtain ⟨money,active,bill⟩ := begin_ok world seen live
  have size : scale w.w xs.length ≤ scale w.w w.n :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ live.2.1)
  have pos := scale_pos w.w w.n
  simp only [openStore]
  refine ⟨active.answer,by omega,charge w 0 (beginEpoch w xs).work money,
    ⟨w.pos,?_,X,money,world,plan,active,rfl⟩,?_⟩
  · simp only [capacity]; omega
  · rw [charge,Nat.mul_zero]; omega

theorem threshold {age used cost : Nat}
    (test : ¬ (age+1 < w.n ∧ used+cost < capacity w)) :
    4096*scale w.w w.n ≤ used+cost+8192*(w.w+1)*(age+1) := by
  by_cases low : used+cost < capacity w
  · have pos := w.pos
    have ageLe : w.n+1 ≤ 2*(age+1) := by omega
    have paid := Nat.mul_le_mul_left (4096*(w.w+1)) ageLe
    rw [← Nat.mul_assoc (4096*(w.w+1)) 2,
      Nat.mul_right_comm 4096 (w.w+1) 2, show 4096*2 = 8192 from rfl] at paid
    rw [scale,← Nat.mul_assoc]
    exact Nat.le_trans paid (Nat.le_add_left _ _)
  unfold capacity at low
  omega

theorem advance_ok (inv : Invariant w s xs (e::es) credit) (legal : Legal w.n xs e) :
    let r := advance w s e
    MaximumPacking (applyEdit xs e) r.answer ∧ r.peak ≤ 16384*scale w.w w.n ∧
    ∃ next, Invariant w r.state (applyEdit xs e) es next ∧
      r.work + next ≤ credit + 65536*rate w.w := by
  obtain ⟨young,space,X,money,world,plan,active,eq⟩ := inv
  obtain ⟨here,rest⟩ := plan.next young
  obtain ⟨peak,paid,update,bill⟩ := stage_ok world active young legal here
  have small := rate_le w.w
  unfold capacity at space
  simp only [advance]
  split
  next keep =>
    refine ⟨update.answer,?_,charge w (s.age+1) (s.used+(stage w s.core e).work) paid,
      ⟨keep.1,keep.2,X,paid,world,rest,update,rfl⟩,?_⟩
    · simp only; omega
    · simp only [eq,charge,Nat.mul_succ]
      omega
  next stop =>
    have receipt := threshold stop
    obtain ⟨Y,fresh,seen,plan'⟩ := epoch_world update.valid es
    obtain ⟨budget,newer,paidReset⟩ := reset_ok update (by omega) fresh seen
    have pos := scale_pos w.w w.n
    refine ⟨newer.answer,?_,charge w 0 (reset w (stage w s.core e).core).work budget,
      ⟨w.pos,?_,Y,budget,fresh,plan',newer,rfl⟩,?_⟩
    · simp only; omega
    · simp only [capacity]; omega
    · rw [Nat.mul_succ] at receipt
      simp only [eq,charge,Nat.mul_zero]
      omega

end Interval.Direct
