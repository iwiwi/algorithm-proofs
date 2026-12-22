module
public import Reach.Peeling

@[expose] public section

/-! A budget for the logarithmic-height recursion. Three levels
are reserved for a pivot. A branch that can exceed one half loses
the three levels that were reserved for two outgoing edges. -/
namespace Reach.Centre
open Flux Tape Thirds Decrement
variable {V E : Type} {p : Ends V E} {t : PredV E} {U : List V} {X L : List E}
    {a : Signal V} {v w : V} {e : E} {n k : Nat}

def credit (n k : Nat) := 6*n.log2 + if k = 2 then 3 else 0

theorem half_log {b n : Nat} (pos : 0 < b) (small : 2*b ≤ n) : b.log2+1 ≤ n.log2 := by
  rw [Nat.le_log2 (by omega),Nat.pow_succ]
  have := Nat.log2_self_le (n := b) (by omega)
  omega

theorem pay {b n m k : Nat} (pos : 0 < b) (shrink : b < n)
    (q : 2*b ≤ n ∨ (k = 2 ∧ m = 0)) :
    credit b (m+1) + 3 ≤ credit n k := by
  rcases q with h|⟨rfl,rfl⟩
  · have := half_log pos h
    unfold credit; split <;> split <;> omega
  · have u := Contours.lg_mono (Nat.le_of_lt shrink)
    unfold credit; simp; omega

variable [DecidableEq V]

def Made (p : Ends V E) (t : PredV E) (a : Signal V) (cap : Nat) :=
  ∃ n h, Clusters p t a n h ∧ h ≤ cap

theorem Made.lower {c b : Nat} (h : Made p t a c) (le : c ≤ b) : Made p t a b := by
  obtain ⟨n,k,q,r⟩ := h
  exact ⟨n,k,q,Nat.le_trans r le⟩

theorem unit_made (p : Ends V E) (t : PredV E) (v : V) (cap : Nat)
    (m : a v = true) (none : ¬∃ x, a x = true ∧ v ≠ x) : Made p t a cap := by
  have same : a = unit v := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [unit,decide_eq_true_eq]
    exact ⟨fun q => Classical.byContradiction (fun n => none ⟨x,q,Ne.symm n⟩),
      fun h => h.symm ▸ m⟩
  rw [same]
  exact ⟨1,0,.leaf v,Nat.zero_le _⟩

theorem Made.join {c d cap : Nat} (h : Arm p t a v w e)
    (ac : Acyclic p t) (few : sparse p t a)
    (left : Made p t (branch p t a e w) c) (right : Made p t (branch p t a e v) d)
    (l : c+1 ≤ cap) (r : d+1 ≤ cap) : Made p t a cap := by
  obtain ⟨n,h1,u,l'⟩ := left
  obtain ⟨m,h2,q,r'⟩ := right
  refine ⟨n+m,max h1 h2 + 1,?_,by omega⟩
  apply Clusters.fork (n := fun i => if i then m else n)
    (h := fun i => if i then h2 else h1) (h.divide ac) few
  intro i
  cases i
  · exact u
  · exact q

end Reach.Centre
