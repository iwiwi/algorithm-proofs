module

public import Interval.PhysMeasure

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

open OrderedKeys (LegalStream)

structure Current (w : Params) (xs : Pool τ.T) (r : Result (State τ)) (budget : Nat)
    (es : List (Edit τ.T)) : Prop where
  exactAnswer : MaximumPacking xs r.answer
  constantRead : Visits (query r.state) r.answer 1
  peak : r.peak ≤ K*w.n
  pay : r.work+outstanding r.state ≤ budget
  localClock : r.work ≤ Width.span w.n
  decode : ∃ s a, Matches w.n r.state s ∧ Shape (effective w).w s.core.slots ∧
    Invariant (effective w) s xs es a

def Verified (w : Params) (xs : Pool τ.T) (r : Result (State τ))
    (budget : Nat) : List (Edit τ.T) → Prop
  | [] => Current w xs r budget []
  | e::es => Current w xs r budget (e::es) ∧
    Verified w (applyEdit xs e) (edit w r.state e) (budget-r.work) es

theorem projection (w : Params) (xs : Pool τ.T) (r : Result (State τ))
    (budget : Nat) (es : List (Edit τ.T)) (h : Verified w xs r budget es) :
    answerChecks (machine τ) w (K*w.n) xs r budget es := by
  induction es generalizing xs r budget with
  | nil =>
    obtain ⟨e,_,p,t,_⟩ := h
    exact ⟨e,p,by omega⟩
  | cons e es ih =>
    obtain ⟨⟨a,_,p,t,_⟩,next⟩ := h
    exact ⟨a,p,by omega,ih _ _ _ next⟩

theorem short_clock {w : Params} {s : Result (Store τ)} {r : Result (State τ)}
    {prev : Nat} (real : Realizes w.n r s prev)
    (old : prev ≤ 150000000000000*w.n) (time : s.work ≤ 17000000000000*w.n^4) :
    r.work ≤ Width.span w.n := by
  have := real.time
  have := powers w.pos
  unfold Width.span K
  omega

theorem continue_run (w : Params) (xs : Pool τ.T) (r : Result (State τ))
    (es : List (Edit τ.T)) (s : Store τ) (a budget : Nat)
    (i : Invariant (effective w) s xs es a)
    (rep : Matches w.n r.state s) (shape : Shape (effective w).w s.core.slots)
    (cached : r.answer = r.state.cached) (space : r.peak ≤ K*w.n)
    (clock : r.work ≤ Width.span w.n) (legal : LegalStream w.n xs es)
    (paid : r.work+outstanding r.state + 22*a + K*(w.w+1)^3*es.length ≤ budget) :
    Verified w xs r budget es := by
  induction es generalizing xs r s a budget with
  | nil =>
    have eq : r.answer = Live.read s := cached.trans rep.cache
    exact ⟨eq.symm ▸ i.answer,cached.symm ▸ output_ok _,space,by omega,clock,⟨s,a,rep,shape,i⟩⟩
  | cons e es ih =>
    have eq : r.answer = Live.read s := cached.trans rep.cache
    have here : Current w xs r budget (e::es) :=
      ⟨eq.symm ▸ i.answer,cached.symm ▸ output_ok _,space,by omega,clock,⟨s,a,rep,shape,i⟩⟩
    obtain ⟨ok,tail⟩ := legal
    obtain ⟨_,_,high,next,inv,bill⟩ := advance_ok (effective_ok w).1 i ok
    have step := edit_ok i rep shape ok
    have before : outstanding r.state ≤ 150000000000000*w.n := by
      rw [outstanding,rep.ctl.host]
      exact old_data i (effective_ok w).1 rep.resident shape
    have localTime := short_clock (w:=w) step before (edit_work i (effective_ok w).1 ok)
    have := step.time
    have := Model.allowance_step w
    rw [List.length_cons,Nat.mul_succ] at paid
    exact ⟨here,ih (applyEdit xs e) (edit w r.state e) _ next (budget-r.work)
      inv step.rep (shape_edit shape e) step.returned (Nat.le_trans step.space high)
      localTime tail (by omega)⟩

theorem measured (w : Params) (xs : Pool τ.T) (es : List (Edit τ.T))
    (valid : Valid w.n xs) (legal : LegalStream w.n xs es) :
    Verified w xs (start w xs) (RAM.budget w xs.length es.length) es := by
  obtain ⟨_,_,space,c,i,pay⟩ := openStore_ok (effective_ok w).1 valid es
  have boot := start_ok w xs valid
  have clock := short_clock (w:=w) boot (Nat.zero_le _)
    (boot_work (w:=effective w) valid (effective_ok w).1)
  have := Model.allowance_start w xs.length
  have := boot.time
  exact continue_run w xs (start w xs) es _ c _ i boot.rep (shape_init ..) boot.returned
    (Nat.le_trans boot.space space) clock legal (by unfold RAM.budget; omega)

theorem theorem4 (τ : Domain) : Compact.Target4 (machine τ) K := by
  intro w xs es valid legal
  exact projection w xs _ _ es (measured w xs es valid legal)

theorem by_capacity (n : Nat) (pos : 0 < n) (xs : Pool τ.T) (es : List (Edit τ.T))
    (valid : Valid n xs) (legal : LegalStream n xs es) :
    let w := byCapacity n pos
    Verified w xs (start w xs)
      (K*(n.log2+2)*(xs.length+1) + K*(n.log2+2)^3*es.length) es :=
  measured (byCapacity n pos) xs es valid legal

end Phys
end Interval.Live
