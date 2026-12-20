module

public import Interval.LiveStore

@[expose] public section

namespace Interval.Live
open Direct
variable {τ : Domain}


/-- The same work pays for the time ledger and twice its amount in
new arena records. The age term pays for actual epoch replacement. -/
def charge (w : Params) (age delta money : Nat) :=
  3*(block w*money) + delta + 15000*(block w*age)

def opening (w : Params) (m : Nat) := block w*(6400*(m+1))
def editTime (w : Params) := block w*(3*stageRate w+15001)

structure Invariant (w : Params) (s : Store τ) (xs : Pool τ.T)
    (es : List (Edit τ.T)) (credit : Nat) : Prop where
  young : s.age < w.n
  seed : s.seed ≤ capacity w
  small : s.delta < capacity w
  cache : s.cached = report s.core.frames
  ledger : ∃ X money, World w X ∧ Covers w X s.age es ∧
    Active w X s.age s.core xs money ∧ credit = charge w s.age s.delta money

variable {w : Params} {s : Store τ} {xs : Pool τ.T} {e : Edit τ.T}
  {es : List (Edit τ.T)} {credit : Nat}

theorem Invariant.answer (h : Invariant w s xs es credit) : MaximumPacking xs (read s) := by
  obtain ⟨_,_,_,_,active,_⟩ := h.ledger
  rw [read,h.cache]; exact active.answer

theorem opening_cost {a b m c : Nat} (h : a+block w*c ≤ block w*(2100*(m+1)))
    (extra : b ≤ block w) :
    a+b+charge w 0 0 c ≤ opening w m := by
  have lift := Nat.mul_le_mul_left (block w)
    (show 3*(2100*(m+1))+1 ≤ 6400*(m+1) by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (block w) 3] at lift
  unfold opening charge
  generalize block w = u at *
  rw [Nat.mul_zero]
  omega

theorem openStore_ok (tight : Narrow w) (live : Valid w.n xs) (es : List (Edit τ.T)) :
    let r := openStore w xs
    MaximumPacking xs r.answer ∧ r.answer = read r.state ∧ r.peak ≤ K*w.n ∧
    ∃ c, Invariant w r.state xs es c ∧ r.work+c ≤ opening w xs.length := by
  obtain ⟨X,world,seen,plan⟩ := epoch_world live es
  obtain ⟨money,active,bill,heap,temp⟩ := begin_ok world seen live tight
  have le := live.2.1
  refine ⟨active.answer,rfl,words_le tight ?_ ?_,charge w 0 0 money,
    ⟨w.pos,?_,?_,rfl,X,money,world,plan,active,rfl⟩,
    opening_cost bill (active.time_out world (Nat.zero_le _))⟩
  · unfold capacity; omega
  · omega
  · change (beginEpoch w xs).heap ≤ _; unfold capacity; omega
  · change 0 < capacity w; unfold capacity; omega

theorem carry_forward {a m d next work heap extra : Nat}
    (paid : work+block w*next ≤ block w*(m+stageRate w))
    (cells : heap ≤ 2*work) (readTime : extra ≤ block w) :
    work + extra + charge w (a+1) (d+heap) next ≤ charge w a d m + editTime w := by
  rw [Nat.mul_add] at paid
  unfold charge editTime
  rw [Nat.mul_succ (block w) a, Nat.mul_add (block w) (3*_),
    Nat.mul_left_comm (block w) 3]
  omega

theorem sweep_price {a m d next work heap extra copy : Nat}
    (paid : work+block w*next ≤ block w*(m+stageRate w))
    (cells : heap ≤ 2*work) (readTime : extra ≤ block w)
    (enough : copy ≤ d+heap) :
    work+copy+extra+charge w (a+1) 0 next ≤ charge w a d m+editTime w := by
  have h := carry_forward (a:=a) (d:=d) paid cells readTime
  unfold charge at *
  omega

theorem epoch_price {a m d next work extra copy fresh : Nat}
    (paid : work+block w*next ≤ block w*(m+stageRate w))
    (readTime : extra ≤ block w)
    (bill : copy+block w*fresh ≤ block w*(5000*w.n)) (age : w.n ≤ a+1) :
    work+copy+extra+charge w 0 0 fresh ≤ charge w a d m+editTime w := by
  have q := Nat.mul_le_mul_left (block w) age
  rw [Nat.mul_succ] at q
  rw [Nat.mul_add] at paid
  rw [Nat.mul_left_comm] at bill
  unfold charge editTime
  rw [Nat.mul_zero, Nat.mul_add (block w) (3*_),Nat.mul_left_comm (block w) 3]
  omega


theorem advance_ok (tight : Narrow w) (inv : Invariant w s xs (e::es) credit)
    (legal : Legal w.n xs e) :
    let r := advance w s e
    MaximumPacking (applyEdit xs e) r.answer ∧ r.answer = read r.state ∧ r.peak ≤ K*w.n ∧
    ∃ next, Invariant w r.state (applyEdit xs e) es next ∧
      r.work + next ≤ credit + editTime w := by
  obtain ⟨young,seed,small,_,X,money,world,plan,active,eq⟩ := inv
  obtain ⟨here,rest⟩ := plan.next young
  obtain ⟨heap,temp,paid,update,bill⟩ := stage_ok world tight active young legal here
  have alloc := stage_le w s.core e
  let v := stage w s.core e
  have before : s.live+v.heap ≤ 4*capacity w := by
    unfold Store.live v
    unfold capacity at *
    omega
  rw [eq]
  simp only [advance,close]
  split
  next cur =>
    split
    next keep =>
      refine ⟨update.answer,rfl,words_le tight ?_ (by omega),charge w (s.age+1) (s.delta+v.heap) paid,
        ⟨cur,seed,keep,rfl,X,paid,world,rest,update,rfl⟩,
        carry_forward bill alloc (update.time_out world (Nat.le_of_lt cur))⟩
      unfold v at before
      omega
    next copy =>
      obtain ⟨fresh,work,size,tmp⟩ := refresh_ok update (Nat.le_of_lt cur) tight
      refine ⟨fresh.answer,rfl,words_le tight ?_ (by omega),charge w (s.age+1) 0 paid,
        ⟨cur,size,?_,rfl,X,paid,world,rest,fresh,rfl⟩,
        sweep_price bill alloc (fresh.time_out world (Nat.le_of_lt cur)) ?_⟩
      · unfold v at before
        unfold capacity at *
        omega
      · change 0 < capacity w; unfold capacity; omega
      · unfold capacity at copy; omega
  next full =>
    obtain ⟨Y,fresh,seen,plan'⟩ := epoch_world update.valid es
    obtain ⟨budget,newer,paidReset,size,tmp⟩ := reset_ok update young fresh seen tight
    refine ⟨newer.answer,rfl,words_le tight ?_ (by omega),charge w 0 0 budget,
      ⟨w.pos,?_,?_,rfl,Y,budget,fresh,plan',newer,rfl⟩,
      epoch_price bill (newer.time_out fresh (Nat.zero_le _)) paidReset (by omega)⟩
    · unfold v at before
      unfold capacity at *
      omega
    · exact Nat.le_trans size (Nat.le_add_left _ _)
    · change 0 < capacity w; unfold capacity; omega

end Interval.Live
