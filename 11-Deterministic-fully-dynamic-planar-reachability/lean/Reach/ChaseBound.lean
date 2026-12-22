module
public import Reach.ChaseCircle

@[expose] public section

/-! A successful first visit has no repeated departures. Finite range gives a computable step bound independently of the stopping predicate. -/
namespace Reach.Chase
open Tape Alg Word
variable {X : Type} {f : Nat → Nat} {x y z k : Nat} {L R : List Nat}

theorem passes (h : Until f x y L) (m : z ∈ L) :
    ∃ R, Until f z y R ∧ R.length ≤ L.length := by
  induction L generalizing x with
  | nil => cases m
  | cons w l ih =>
    obtain ⟨rfl,t⟩ := step_line h.walk
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,h,Nat.le_refl _⟩
    obtain ⟨R,a,b⟩ := ih ⟨t,rfl,fun _ q => h.openRun _ (.tail _ q)⟩ m
    exact ⟨_,a,Nat.le_succ_of_le b⟩

theorem simple (h : Until f x y L) : L.Nodup := by
  induction L generalizing x with
  | nil => exact .nil
  | cons w l ih =>
    obtain ⟨rfl,t⟩ := step_line h.walk
    have a : Until f (f x) y l := ⟨t,rfl,fun _ q => h.openRun _ (.tail _ q)⟩
    refine List.nodup_cons.mpr ⟨?_,ih a⟩
    intro m
    obtain ⟨r,u,p⟩ := passes a m
    rw [(u.unique h).2,List.length_cons] at p
    omega

theorem walks_in (h : Line f x y L) (g : ∀ i, f i ∈ R) (p : x ∈ R) : L ⊆ R := by
  induction h with
  | stop => simp
  | go _ ih => exact List.cons_subset.mpr ⟨p,ih (g _)⟩

theorem range_length (h : Until f x y L) (g : ∀ i, f i ∈ R) : L.length ≤ R.length + 1 := by
  apply Same.smaller (r:=x::R) (simple h)
  exact walks_in h.walk (fun _ => .tail _ (g _)) (.head _)

end Reach.Chase
