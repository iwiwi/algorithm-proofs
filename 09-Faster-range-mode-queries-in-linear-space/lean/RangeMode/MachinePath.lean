module

public import RangeMode.Target

@[expose] public section

namespace RangeMode.Machine
open RAM

/-- Every address used, including on a load, must lie in the stated work area. -/
def Access (M : Nat) (s : State) : Instr → Prop
  | .load _ a => s.reg a < M
  | .store a _ => s.reg a < M
  | _ => True

def Within (M : Nat) (p : Program) (w : Nat) (s : State) (t : Nat) :=
  ∀ i, i < t → ∀ ins, p[(run p w s i).pc]? = some ins → Access M (run p w s i) ins

inductive Path (M : Nat) (p : Program) (w : Nat) : State → State → Nat → Prop
  | stay (s) : Path M p w s s 0
  | step {s ins} (fetch : p[s.pc]? = some ins) (ok : Access M s ins) :
      Path M p w s (exec w s ins) 1
  | join {s a b t u} (l : Path M p w s a t) (r : Path M p w a b u) :
      Path M p w s b (t+u)

theorem run_add (p : Program) (w : Nat) (s : State) (t u : Nat) :
    run p w s (t+u) = run p w (run p w s t) u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [Nat.add_succ,run,ih]; rfl

theorem Path.sound {M p w s b t} (h : Path M p w s b t) :
    run p w s t = b ∧ Within M p w s t := by
  induction h with
  | stay => exact ⟨rfl, fun i hi => by omega⟩
  | @step s ins h ok =>
    constructor
    · simp [run,h]
    · intro i hi a ha
      have : i = 0 := by omega
      subst i
      rw [run,h] at ha
      cases ha
      exact ok
  | @join s a b t u _ _ hl hr =>
    constructor
    · rw [run_add,hl.1,hr.1]
    · intro i hi
      by_cases h : i < t
      · exact hl.2 i h
      · rw [show i = t+(i-t) by omega,run_add,hl.1]
        exact hr.2 _ (by omega)

/-- The compiled segment at any absolute starting address. -/
def At (p : Program) (i : Nat) (c : Program) : Prop :=
  ∀ j ins, c[j]? = some ins → p[i+j]? = some ins

theorem At.left {p i a b} (h : At p i (a++b)) : At p i a := by
  intro j ins hj
  apply h
  obtain ⟨hj',_⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.getElem?_append_left hj',hj]

theorem At.right {p i a b} (h : At p i (a++b)) : At p (i+a.length) b := by
  intro j ins hj
  rw [Nat.add_assoc]
  apply h
  rw [List.getElem?_append_right (by omega)]
  simpa

theorem At.one {p i a} (h : At p i [a]) : p[i]? = some a := h 0 a rfl

theorem At.here (c : Program) : At c 0 c := by
  intro j ins h
  simpa using h

end RangeMode.Machine
