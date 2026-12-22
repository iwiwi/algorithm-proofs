module

public import RangeMode.AgLayout

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- A half-open physical arena. Only its suffix starting at lo may change.
The instruction word width is independent of both endpoints. -/
structure Arena where
  w : Nat
  lo : Nat
  hi : Nat

def EqTo (k : Nat) (x y : Tape) : Prop := ∀ i<k, x i=y i

theorem EqTo.refl (k : Nat) (x : Tape) : EqTo k x x := fun _ _ => rfl

theorem EqTo.trans {k x y z} (h : EqTo k x y) (g : EqTo k y z) : EqTo k x z :=
  fun i hi => (h i hi).trans (g i hi)

theorem EqTo.weaken {k n x y} (h : EqTo k x y) (hn : n≤k) : EqTo n x y :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hn)

theorem EqTo.put {k x y} (h : EqTo k x y) {j : Nat} (hj : k≤j) (v : Nat) :
    EqTo k (RAM.put x j v) y := by
  intro i hi; rw [RAM.put,ite_eq_right (by omega),h i hi]

theorem EqTo.after {k j : Nat} (h : k≤j) (r : Tape) (v : Nat) :
    EqTo k (RAM.put r j v) r := (EqTo.refl _ _).put h _

structure Trace (a : Arena) (p : Program) (s u : State) (t : Nat) : Prop where
  path : Path a.hi p a.w s u t
  keep : ∀ j≤t, EqTo a.lo (run p a.w s j).mem s.mem

variable {a : Arena} {p : Program} {s u v : State} {k t : Nat}

theorem Trace.nil (a : Arena) (p : Program) (s : State) : Trace a p s s 0 :=
  ⟨.stay _, fun i hi => by rw [Nat.eq_zero_of_le_zero hi,run]; exact EqTo.refl _ _⟩

theorem Trace.step {i : Instr} (fetch : p[s.pc]? = some i) (access : Access a.hi s i)
    (keep : EqTo a.lo (exec a.w s i).mem s.mem) :
    Trace a p s (exec a.w s i) 1 := by
  refine ⟨.step fetch access,?_⟩
  intro j hj
  rcases show j=0 ∨ j=1 by omega with h|h
  · rw [h,run]; exact EqTo.refl _ _
  simp only [h,run,fetch]
  exact keep

theorem Trace.last (h : Trace a p s u t) : EqTo a.lo u.mem s.mem := by
  simpa only [h.path.sound.1] using h.keep t (Nat.le_refl _)

theorem Trace.thenDo (h : Trace a p s u t) (g : Trace a p u v k) : Trace a p s v (t+k) := by
  refine ⟨h.path.join g.path,?_⟩
  intro j hj
  by_cases ht : j≤t
  · exact h.keep _ ht
  rw [show j=t+(j-t) by omega,run_add,h.path.sound.1]
  exact (g.keep _ (by omega)).trans h.last

theorem Trace.valid (h : Trace a p s u t) (hs : Valid a.w s) : Valid a.w u :=
  h.path.valid hs

theorem Trace.finish (h : Trace a p s u t) (halt : p[u.pc]? = some .halt) :
    Finishes p a.w s (t+1) u ∧ Within a.hi p a.w s (t+1) ∧
    ∀ j≤t+1, EqTo a.lo (run p a.w s j).mem s.mem := by
  obtain ⟨hs,hw⟩ := h.path.sound
  refine ⟨⟨Nat.succ_pos _,hs,halt⟩,?_,?_⟩
  · intro j hj ins he
    by_cases ht : j<t
    · exact hw j ht _ he
    rw [show j=t by omega,hs,halt] at he
    cases he; trivial
  intro j hj
  by_cases ht : j≤t
  · exact h.keep _ ht
  rw [show j=t+1 by omega,run,hs]; dsimp only; rw [halt]
  exact h.last

end RangeMode.AG
