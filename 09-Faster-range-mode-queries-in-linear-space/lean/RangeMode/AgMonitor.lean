module

public import RangeMode.AgQueryTheorem

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/- The verification program below simulates the fixed query list on
untrusted candidate indices. Reject illegal accesses by stalling on
the offending instruction. The halt test cannot then succeed. -/
namespace Monitor

def safe (h U : Nat) (s : State) : Instr → Bool
  | .load _ a => decide (s.reg a<U)
  | .store a b => decide (s.reg a<U) &&
      (decide (h≤s.reg a) || decide (s.mem (s.reg a)=s.reg b))
  | _ => true

def turn (h U w : Nat) (s : State) (i : Instr) :=
  if safe h U s i then exec w s i else s

def tick (q : Program) (h U w : Nat) (s : State) :=
  match q[s.pc]? with
  | none => s
  | some i => turn h U w s i

def play (q : Program) (h U w : Nat) (s : State) : Nat → State
  | 0 => s
  | j+1 => tick q h U w (play q h U w s j)

def stopped (q : Program) (s : State) := q[s.pc]?=some .halt

variable {s v : State} {i : Instr} {q : Program} {h U w t j : Nat}

theorem safe_iff :
    safe h U s i ↔ Machine.Access U s i ∧ EqTo h (exec w s i).mem s.mem := by
  cases i with
  | store a b =>
    simp only [safe,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      Machine.Access,exec]
    apply and_congr_right
    intro _
    constructor
    · rintro (hj|he)
      · exact EqTo.after hj _ _
      intro k _
      rw [put]; split
      · subst k; exact he.symm
      rfl
    intro hh
    rcases Nat.lt_or_ge (s.reg a) h with hu|hu
    case inr => exact Or.inl hu
    have := hh (s.reg a) hu
    simp only [put,ite_true] at this
    exact Or.inr this.symm
  | load => simp [safe,Machine.Access,exec,EqTo.refl]
  | _ => simp [safe,Machine.Access,exec,EqTo.refl]

theorem lockstep (hs : Within U q w s t)
    (hm : ∀ k≤t, EqTo h (run q w s k).mem s.mem) (hj : j≤t) :
    play q h U w s j=run q w s j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [play,ih (by omega),tick,run]; dsimp only
    cases he : q[(run q w s j).pc]? with
    | none => rfl
    | some i =>
      have hh := hm (j+1) hj
      rw [run] at hh; dsimp only at hh; rw [he] at hh
      have hv : safe h U (run q w s j) i := (safe_iff (w:=w)).mpr
        ⟨hs j hj i he, fun k hk => (hh k hk).trans (hm j (by omega) k hk).symm⟩
      simp only [turn,hv,ite_true]

theorem play_tail (q : Program) (h U w : Nat) (s : State) (j t : Nat) :
    play q h U w s (j+t)=play q h U w (play q h U w s j) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.add_succ,play,ih]; rfl

theorem stall (he : tick q h U w s=s) (t : Nat) : play q h U w s t=s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [play,ih,he]

theorem halted (he : stopped q s) (h U w : Nat) : tick q h U w s=s := by
  rw [tick,he]; rfl

theorem accepts (he : stopped q (play q h U w s t)) :
    Trace ⟨w,h,U⟩ q s (play q h U w s t) t := by
  induction t generalizing s with
  | zero => exact Trace.nil ..
  | succ t ih =>
    rw [Nat.add_comm,play_tail] at he ⊢
    change stopped q (play q h U w (tick q h U w s) t) at he
    have hg : ∃ i, q[s.pc]?=some i ∧ safe h U s i := by
      cases hh : q[s.pc]? with
      | none =>
        have hs : tick q h U w s=s := by rw [tick,hh]
        rw [hs,stall hs] at he
        exact False.elim (by rw [stopped,hh] at he; contradiction)
      | some i =>
        cases ht : safe h U s i with
        | true => exact ⟨_,rfl,ht⟩
        | false =>
          have hs : tick q h U w s=s := by rw [tick,hh]; simp [turn,ht]
          rw [hs,stall hs,stopped,hh] at he
          cases he
          cases ht
    obtain ⟨i,hi,hv⟩ := hg
    have hh := (safe_iff (w:=w)).mp hv
    have hx : Trace ⟨w,h,U⟩ q s (tick q h U w s) 1 := by
      simp only [tick,hi,turn,hv,ite_true]
      exact Trace.step hi hh.1 hh.2
    exact hx.thenDo (ih he)

end Monitor

end RangeMode.AG
