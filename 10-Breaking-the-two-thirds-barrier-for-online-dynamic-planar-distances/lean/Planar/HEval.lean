module
public import Planar.HTrace

@[expose] public section

namespace Planar.SCPU.Heap
open State

variable {K i j n : Nat} {s t u : Store} {p : Cmd} {a b c : State} {m : Nat}

theorem Store.positive (s : Store) (K i f) : 0 < s.fee K i f := by
  cases f <;> simp [fee] <;> omega

theorem State.positive (h : a.tick K = some (b,n)) : 0 < n := by
  cases a with
  | run s i c l =>
    cases c with
    | op f => exact (Prod.mk.inj (Option.some.inj h)).2 ▸ s.positive K i f
    | _ => rw [←(Prod.mk.inj (Option.some.inj h)).2];decide
  | ret s j l =>
    cases l with
    | nil => contradiction
    | cons q r =>
      cases q with
      | enter =>
        rw [tick] at h
        split at h
        · rw [←(Prod.mk.inj (Option.some.inj h)).2];decide
        split at h <;> rw [←(Prod.mk.inj (Option.some.inj h)).2] <;> decide
      | _ => rw [←(Prod.mk.inj (Option.some.inj h)).2];decide

theorem Path.follow (e : Path K a b n) (f m : Nat) (u : n < f) :
    ∃ g, f ≤ n+g ∧ 0 < g ∧ State.eval K f a m = State.eval K g b (m+n) := by
  induction e generalizing f m with
  | tick _ _ h =>
    have := State.positive h
    cases f with
    | zero => omega
    | succ f =>
      refine ⟨f,by omega,by omega,?_⟩
      rw [State.eval,h]
      intro s j eq;subst_vars;contradiction
  | join _ _ l r =>
    obtain ⟨g,x,_,a⟩ := l f m (by omega)
    obtain ⟨j,y,w,b⟩ := r g _ (by omega)
    exact ⟨j,by omega,w,by rw [a,b,Nat.add_assoc]⟩

theorem Trace.eval (h : Trace K p s i t j n) (d : n ≤ K) :
    execute K p s i = some (t,j,n) := by
  obtain ⟨k,_,l,g⟩ := Path.follow h (K+1) 0 (by omega)
  unfold execute;rw [g,Nat.zero_add]
  cases k with
  | zero => omega
  | succ => rfl

theorem Trace.unique (h : Trace K p s i t j n) (d : n ≤ K)
    (q : Trace K p s i u m k) (g : k ≤ K) : t = u ∧ j = m ∧ n = k := by
  have e := Option.some.inj ((h.eval d).symm.trans (q.eval g))
  exact ⟨(Prod.mk.inj e).1,Prod.mk.inj (Prod.mk.inj e).2⟩

end Planar.SCPU.Heap
