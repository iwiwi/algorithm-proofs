module

public import RangeMode.MachineRules

@[expose] public section

namespace RangeMode.Machine
open RAM

/-- Loop induction with independent start and stop. A single iteration
    may use the entire host machine memory subject to the common bound. -/
theorem repeatTo {M : Nat} {x y : Exp} {body : Cmd} {start stop cost : Nat}
    (I : Nat → Tape → Tape → Prop) (hs : start ≤ stop)
    (guard : ∀ i, start ≤ i → i ≤ stop → ∀ r m, I i r m →
      Good M r m x i ∧ Good M r m y stop)
    (step : ∀ i, start ≤ i → i < stop → ∀ r m, I i r m →
      ∃ u v, I (i+1) u v ∧ Exec M body r m u v cost)
    {r m} (init : I start r m) :
    ∃ u v, I stop u v ∧ Exec M (.loop x y body) r m u v (1+(stop-start)*(1+cost)) := by
  suffices h : ∀ d i, start ≤ i → i+d = stop → ∀ a b, I i a b →
      ∃ u v, I stop u v ∧ Exec M (.loop x y body) a b u v (1+d*(1+cost)) from
    h (stop-start) start (Nat.le_refl _) (Nat.add_sub_of_le hs) r m init
  intro d
  induction d with
  | zero =>
    intro i hi he a b h
    have e : i = stop := by omega
    subst i
    obtain ⟨hx,hy⟩ := guard stop hi (Nat.le_refl _) a b h
    exact ⟨a,b,h,(last ⟨hy.1,hx.1,by rw [hx.2,hy.2]; omega⟩).le (by omega)⟩
  | succ d ih =>
    intro i hi he a b h
    obtain ⟨hx,hy⟩ := guard i hi (by omega) a b h
    obtain ⟨u,v,h1,e1⟩ := step i hi (by omega) a b h
    obtain ⟨p,q,h2,e2⟩ := ih (i+1) (by omega) (by omega) u v h1
    exact ⟨p,q,h2,(again ⟨hx.1,hy.1,by rw [hx.2,hy.2]; omega⟩ e1 e2).le
      (by rw [Nat.succ_mul]; omega)⟩

theorem repeatReg {M : Nat} {m : Tape} {x y : Exp} {body : Cmd} {start stop cost : Nat}
    (I : Nat → Tape → Prop) (hs : start ≤ stop)
    (guard : ∀ i, start ≤ i → i ≤ stop → ∀ r, I i r →
      Good M r m x i ∧ Good M r m y stop)
    (step : ∀ i, start ≤ i → i < stop → ∀ r, I i r →
      ∃ u, I (i+1) u ∧ Exec M body r m u m cost)
    {r} (init : I start r) :
    ∃ u, I stop u ∧ Exec M (.loop x y body) r m u m (1+(stop-start)*(1+cost)) := by
  have h := repeatTo (M := M) (x := x) (y := y) (body := body) (cost := cost)
    (fun i a b => I i a ∧ b = m) hs
    (fun i hi hj a b h => h.2.symm ▸ guard i hi hj a h.1)
    (fun i hi hj a b h => by
      obtain ⟨u,hu,eu⟩ := step i hi hj a h.1
      exact ⟨u,m,⟨hu,rfl⟩,by rw [h.2]; exact eu⟩) (r := r) (m := m) ⟨init,rfl⟩
  obtain ⟨u,v,⟨hu,rfl⟩,e⟩ := h
  exact ⟨u,hu,e⟩

end RangeMode.Machine
