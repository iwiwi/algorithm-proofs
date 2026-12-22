module
public import Reach.HubLeader

@[expose] public section

/-! Correctness of the deterministic assignment. The job uses a list covering the source of each constraint. Duplicates and isolated vertices cause no special cases. -/
namespace Reach.Hub
open Alg Word
variable {I J K X Y Z : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {n i j x y z k : Nat}
variable {G H : Wiring} {a b c : Lit} {s : Nat → Bool} {l r : Bool}
variable {L M N : List Nat} {T : Tree Bool}

theorem choose (q : Sat G H s) (u : x ∈ L)
    (p : Path (rule2 G H) (x,false) (y,r)) :
    sign (run G H L) x = (if r then !(sign (run G H L) y) else sign (run G H L) y) := by
  obtain ⟨M,z,N,l,rfl,e,h⟩ := leader (G:=G) (H:=H) (a:=(x,false)) (L:=L)
    ⟨x,u,false,.nil⟩
  have k := recover q e h N
  cases r
  · simp [sign,k,recover q (e.walk p) (h.trans p) N]
  have d := recover q (e.walk p).twin (dual (h.trans p)) N
  change (run G H _).get (address (y,false)) = some (!l) at d
  simp [sign,k,d]

def covered (G : Wiring) (L : List Nat) := ∀ x y, link G x y → x ∈ L

theorem correct (w : ∃ s, Sat G H s) (p : covered G L) (q : covered H L) :
    Sat G H (sign (run G H L)) := by
  obtain ⟨s,h⟩ := w
  constructor
  · intro x y t
    exact choose (y:=y) (r:=false) h (p _ _ t) (.edge (.inl (.inl ⟨rfl,t⟩)))
  intro x y t
  have d := choose (y:=y) (r:=true) h (q _ _ t) (.edge (.inl (.inr ⟨by simp,t⟩)))
  simp only [ite_true] at d
  rw [d]; simp

theorem fast_sign {R : I → Tree Bool} {f : I → Nat} (v : Quick Γ R) (p : Quick Γ f) :
    Quick Γ (fun i => sign (R i) (f i)) :=
  (v.get ((constant _ 0).code (p.code (constant _ 0)))).getD (flag _ false)

end Reach.Hub
