module

public import Interval.DirectEpoch

@[expose] public section

/-!
End-to-end deterministic raw comparison theorem. Width is specified
only through capacity. No numeric bound or discreteness of the domain
is required. Cost fields include reporting.
-/
namespace Interval.Direct

open OrderedKeys (LegalStream)
variable {τ : Domain}

def CubicTarget {S : Type} (m : Machine S τ.T) (k : Nat) : Prop :=
  ∀ (w : Params) (xs : Pool τ.T) (es : List (Edit τ.T)),
    Valid w.n xs → LegalStream w.n xs es →
    answerChecks m w (k*16384*(w.w+1)^2*(w.n+1)) xs (m.init w xs)
      (k*2048*(w.w+1)^2*(xs.length+1) + k*65536*(w.w+1)^3*es.length) es

structure Clock (τ : Domain) (k : Nat) where
  first : Params → Pool τ.T → Nat
  step : Params → Store τ → Edit τ.T → Nat
  first_le : ∀ {w xs}, Valid w.n xs →
    first w xs ≤ k*(w.w+1)*(openStore w xs).work
  step_le : ∀ {w xs s c e es}, Invariant w s xs (e::es) c → Legal w.n xs e →
    step w s e ≤ k*(w.w+1)*(advance w s e).work

def price (k d ticks : Nat) (r : Result (Store τ)) : Result (Store τ) :=
  {r with work := ticks,peak := k*(d+1)*r.peak}

def machine {k : Nat} (clk : Clock τ k) : Machine (Store τ) τ.T where
  init w xs := price k w.w (clk.first w xs) (openStore w xs)
  step w s e := price k w.w (clk.step w s e) (advance w s e)

theorem space_eq (k d n h : Nat) :
    k*(d+1)*(h*scale d n) = k*h*(d+1)^2*(n+1) := by
  rw [Nat.mul_mul_mul_comm,scale,Nat.pow_two]
  simp only [Nat.mul_assoc]

theorem time_eq (k d : Nat) : k*(d+1)*(65536*rate d) = k*65536*(d+1)^3 := by
  unfold rate
  rw [Nat.mul_mul_mul_comm,Nat.pow_succ (d+1) 2, Nat.mul_comm (d+1) ((d+1)^2)]

theorem Clock.cubic {k : Nat} (clk : Clock τ k) : CubicTarget (machine clk) k := by
  intro w xs es valid trace
  let block := k*(w.w+1)
  let time := k*65536*(w.w+1)^3
  let space := k*16384*(w.w+1)^2*(w.n+1)
  have go (s : Pool τ.T) (r : Result (Store τ)) (credit budget : Nat) (es : List (Edit τ.T))
      (hi : Invariant w r.state s es credit) (ok : MaximumPacking s r.answer)
      (mem : r.peak ≤ space) (hs : LegalStream w.n s es)
      (pay : r.work + block*credit + time*es.length ≤ budget) :
      answerChecks (machine clk) w space s r budget es := by
    induction es generalizing s r credit budget with
    | nil => exact ⟨ok,mem,by omega⟩
    | cons e es ih =>
      obtain ⟨allowed,more⟩ := hs
      obtain ⟨ok',mem',next,hi',cost⟩ := advance_ok hi allowed
      have priced := Nat.mul_le_mul_left (k*(w.w+1)) cost
      rw [Nat.mul_add (k*(w.w+1)),Nat.mul_add (k*(w.w+1)),time_eq] at priced
      have space' := Nat.mul_le_mul_left (k*(w.w+1)) mem'
      rw [space_eq] at space'
      have bill : clk.step w r.state e + block*next ≤ block*credit + time :=
        Nat.le_trans (Nat.add_le_add_right (clk.step_le hi allowed) _) priced
      simp only [List.length_cons,Nat.mul_succ] at pay
      refine ⟨ok,mem,by omega,ih _ ((machine clk).step w r.state e) next _ hi' ok' space' more ?_⟩
      change clk.step w r.state e + block*next + time*es.length ≤ budget-r.work
      omega
  obtain ⟨ok,mem,credit,hi,pay⟩ := openStore_ok valid es
  have init := Nat.mul_le_mul_left (k*(w.w+1)) pay
  rw [Nat.mul_add,space_eq] at init
  have peak := Nat.mul_le_mul_left (k*(w.w+1)) mem
  rw [space_eq] at peak
  apply go xs ((machine clk).init w xs) credit _ es hi ok peak trace
  exact Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right
    (clk.first_le valid) _) init) _

def blockClock (τ : Domain) : Clock τ 1 where
  first w xs := 1*(w.w+1)*(openStore w xs).work
  step w s e := 1*(w.w+1)*(advance w s e).work
  first_le _ := Nat.le_refl _
  step_le _ _ := Nat.le_refl _

def scheduler (τ : Domain) : Machine (Store τ) τ.T := machine (blockClock τ)

theorem scheduler_cubic (τ : Domain) : CubicTarget (scheduler τ) 1 :=
  (blockClock τ).cubic

end Interval.Direct
