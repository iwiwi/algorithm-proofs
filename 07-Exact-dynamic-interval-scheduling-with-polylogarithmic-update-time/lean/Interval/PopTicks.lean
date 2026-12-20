module

public import Interval.CarryTicks

@[expose] public section

namespace Interval.Direct.Tick
open OrderedKeys (Tree)
variable {τ : Domain}

def owner (i : Job τ.T) : Tree τ → Nat
  | .empty => 1
  | .node _ x l r => 1 + if leftOf x i then owner i l else owner i r

theorem owner_le (i : Job τ.T) (t : Tree τ) : owner i t ≤ t.height+1 := by
  induction t with
  | empty => exact Nat.le_refl _
  | node m x l r il ir =>
    rw [owner,Tree.height]; split <;> omega

end Interval.Direct.Tick

namespace Interval.Direct.Meter
open OrderedKeys (Tree)
variable {τ : Domain}

def liftDeletion (w : Params) (t : Tree τ) (i : Job τ.T)
    (b : Frame τ) (tail : Costed (Update τ)) : Costed (Update τ) :=
  let z := revise w none i t b.patch (current tail.value.frames)
  ⟨⟨⟨b.rank,z.value.patch⟩ :: tail.value.frames,1+z.value.work+tail.value.work⟩,
   1+Tick.owner i t+z.ticks+tail.ticks⟩

def pop (w : Params) (t : Tree τ) (i : Job τ.T) : Frames τ → Costed (Update τ)
  | [] => ⟨⟨[],1⟩,1⟩
  | b :: bs =>
    let tail := if b.patch.bag.owns i t then ⟨⟨bs,0⟩,0⟩ else pop w t i bs
    liftDeletion w t i b tail

variable {X : Times τ} {w : Params} {t : Tree τ} {s : Frames τ}
  {p q : Pool τ.T} {i : Job τ.T} {age c : Nat}

theorem pop_ok (world : World w X) (short : t.height ≤ height w.w)
    (ch : Chain X t age s p c) (e : Excise p i q) :
    let b := Direct.pop w t i s
    Accounts w b b.work (pop w t i s) := by
  induction s generalizing age p q c with
  | nil =>
    have := excise_mem e
    rw [ch.2.1] at this
    contradiction
  | cons b bs ih =>
    obtain ⟨zone,f,A,cl,cb,prev,layer,_,_⟩ := ch
    have find := layer.here.payload.find (List.filter_sublist.subset) zone (excise_mem e)
    have test : b.patch.bag.owns i t = true ↔ f (num X i) = true := by
      rw [find,localJobs,List.mem_filter,and_iff_right (excise_mem e)]
    let tail : Update τ := if b.patch.bag.owns i t then ⟨bs,0⟩ else Direct.pop w t i bs
    let tail' : Costed (Update τ) :=
      if b.patch.bag.owns i t then ⟨⟨bs,0⟩,0⟩ else pop w t i bs
    have info : Accounts w tail tail.work tail' ∧
        Index X none t (older X f q) (current tail.frames) := by
      unfold tail tail'
      split
      next own =>
        have yes := test.mp own
        have same : older X f p = older X f q :=
          excise_skip e (g := fun j => !f (num X j)) (by simp [yes])
        rw [same] at prev
        exact ⟨⟨rfl,Nat.zero_le _⟩,prev.index⟩
      next absent =>
        have no := Bool.eq_false_iff.mpr (mt test.mpr absent)
        have cut : Excise (older X f p) i (older X f q) :=
          excise_pass (g := fun j => !f (num X j)) e (by simp [no])
        obtain ⟨_,_,next,_⟩ := Direct.pop_ok world short prev cut
        exact ⟨ih prev cut,next.index⟩
    obtain ⟨⟨eq,pay⟩,base⟩ := info
    obtain ⟨ez,cz⟩ := revise_ok world zone e layer base
    have price : 1+Tick.owner i t ≤ tariff w := by
      have := Tick.owner_le i t
      unfold height at short
      unfold tariff line; omega
    change Accounts w (Direct.liftDeletion w t i b tail) (Direct.liftDeletion w t i b tail).work
      (liftDeletion w t i b tail')
    simp only [Accounts,liftDeletion,Direct.liftDeletion,eq,ez,true_and,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (Nat.add_le_add price cz) pay

end Interval.Direct.Meter
