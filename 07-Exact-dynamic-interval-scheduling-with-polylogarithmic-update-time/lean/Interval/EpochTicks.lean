module

public import Interval.StartTicks

@[expose] public section

namespace Interval.Direct.Meter
variable {τ : Domain}

def answerTicks (s : Core τ) := 1+Tick.get .bot (current s.frames).top

def openStore (w : Params) (xs : Pool τ.T) : Costed (Result (Store τ)) :=
  let u := beginEpoch w xs
  let s := u.value.core
  let used := u.value.work
  ⟨⟨⟨s,0,used⟩,report s.frames,used,used⟩,u.ticks+answerTicks s⟩

def advance (w : Params) (s : Store τ) (e : Edit τ.T) : Costed (Result (Store τ)) :=
  let u := stage w s.core e
  let used := s.used+u.value.work
  if s.age+1 < w.n ∧ used < capacity w then
    ⟨⟨⟨u.value.core,s.age+1,used⟩,report u.value.core.frames,u.value.work,used⟩,
     u.ticks+answerTicks u.value.core⟩
  else
    let b := reset w u.value.core
    ⟨⟨⟨b.value.core,0,b.value.work⟩,report b.value.core.frames,
       u.value.work+b.value.work,used+b.value.work⟩,
     u.ticks+b.ticks+answerTicks b.value.core⟩

variable {w : Params} {xs : Pool τ.T} {s : Store τ} {e : Edit τ.T}
  {es : List (Edit τ.T)} {credit : Nat}

theorem answer_le {X : Times τ} {a c : Nat} {u : Core τ} (world : World w X)
    (active : Active w X a u xs c) : answerTicks u ≤ 16*line w := by
  obtain ⟨_,_,ch,_⟩ := active.ledger
  obtain ⟨_,shows,_⟩ := ch.index.root.rep
  have p := (Tick.bound world ch.zone.axis.point shows).point .bot
  have pos : 1 ≤ line w := Nat.succ_pos _
  unfold answerTicks
  omega

theorem openStore_ok (live : Valid w.n xs) :
    let r := Direct.openStore w xs
    Accounts w r r.work (openStore w xs) := by
  obtain ⟨_,world,seen,_⟩ := epoch_world live []
  obtain ⟨eq,pay⟩ := begin_ok world seen live
  obtain ⟨_,state,_⟩ := Direct.begin_ok world seen live
  have := answer_le world state
  simp only [Accounts,openStore,Direct.openStore,eq,true_and]
  omega

theorem advance_ok (inv : Invariant w s xs (e::es) credit) (legal : Legal w.n xs e) :
    let r := Direct.advance w s e
    Accounts w r r.work (advance w s e) := by
  obtain ⟨young,_,_,_,world,plan,active,_⟩ := inv
  have here := (plan.next young).1
  obtain ⟨eq,pay⟩ := stage_ok world active young legal here
  obtain ⟨_,_,update,_⟩ := Direct.stage_ok world active young legal here
  simp only [advance,Direct.advance,eq]
  split
  · have := answer_le world update
    simp only [Accounts,true_and]
    omega
  obtain ⟨_,fresh,seen,_⟩ := epoch_world update.valid es
  obtain ⟨_,newer,_⟩ := Direct.reset_ok update (by omega) fresh seen
  have := answer_le fresh newer
  obtain ⟨ez,cz⟩ := reset_ok update
  simp only [Accounts,ez,true_and,Nat.mul_add]
  omega

def clock (τ : Domain) : Clock τ 512 where
  first w xs := (openStore w xs).ticks
  step w s e := (advance w s e).ticks
  first_le v := (openStore_ok v).2
  step_le inv legal := (advance_ok inv legal).2

def priced (w : Params) (z : Costed (Result (Store τ))) := price 512 w.w z.ticks z.value

def clocked (τ : Domain) : Machine (Store τ) τ.T where
  init w xs := priced w (openStore w xs)
  step w s e := priced w (advance w s e)

theorem init_eq (live : Valid w.n xs) :
    (clocked τ).init w xs = (machine (clock τ)).init w xs := by
  simp only [clocked,priced,clock,machine,(openStore_ok live).1]

theorem step_eq (inv : Invariant w s xs (e::es) credit) (legal : Legal w.n xs e) :
    (clocked τ).step w s e = (machine (clock τ)).step w s e := by
  simp only [clocked,priced,clock,machine,(advance_ok inv legal).1]

theorem transfer {r : Result (Store τ)} {space budget : Nat}
    (inv : Invariant w r.state xs es credit) (trace : OrderedKeys.LegalStream w.n xs es)
    (spec : answerChecks (machine (clock τ)) w space xs r budget es) :
    answerChecks (clocked τ) w space xs r budget es := by
  induction es generalizing xs r credit budget with
  | nil => exact spec
  | cons e es ih =>
    obtain ⟨allowed,more⟩ := trace
    obtain ⟨ok,pk,paid,after⟩ := spec
    obtain ⟨_,_,_,next,_⟩ := Direct.advance_ok inv allowed
    refine ⟨ok,pk,paid,?_⟩
    rw [step_eq inv allowed]
    exact ih next more after

theorem clocked_cubic (τ : Domain) : CubicTarget (clocked τ) 512 := by
  intro w xs es live trace
  obtain ⟨_,_,_,inv,_⟩ := Direct.openStore_ok live es
  rw [init_eq live]
  exact transfer inv trace ((clock τ).cubic w xs es live trace)

end Interval.Direct.Meter
