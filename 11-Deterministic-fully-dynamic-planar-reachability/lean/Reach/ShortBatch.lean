module
public import Reach.Maintain

@[expose] public section

/-! Replay a batch of primitive support changes in order. Only
the final component drawing is used for the archive. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}
variable {K M : List E} {R S T : PredV V} {b₀ : Bool} {u v w : V} {g : E}
open Patch Model
variable {s z z' : Live E} {N w bnd : Nat} {S₀ : PredV E}
  {next : Live E → Operation E → Live E} {inv : Live E → Prop}
  {step : Live E → (V → VertexTree V) → Operation E → V → VertexTree V}

inductive Batch (p : Ends V E) (next : Live E → Operation E → Live E)
    (step : Live E → (V → VertexTree V) → Operation E → V → VertexTree V) :
    Live E → (V → VertexTree V) → Nat → Live E → (V → VertexTree V) → Prop where
  | nil (s : Live E) (B : V → VertexTree V) : Batch p next step s B 0 s B
  | cons {s : Live E} {B : V → VertexTree V} {o : Operation E} {i : Nat} {z : Live E} {C : V → VertexTree V} : small p (next s o).live →
      Batch p next step (next s o) (step s B o) i z C →
      Batch p next step s B (i+1) z C

theorem Controller.batch (h : Controller p U w S₀ s B next inv step)
    (run : Batch p next step z C i z' D) (l : inv z) (a : tracks p U z.tree C) :
    inv z' ∧ tracks p U z'.tree D ∧ Budget (diff C D) (i*(2*toll U.length)) := by
  induction run with
  | nil =>
    rw [Nat.zero_mul]
    exact ⟨l,a,self _⟩
  | @cons s B o i z C c _ ih =>
    obtain ⟨g,change⟩ := h.move s B o l a c
    obtain ⟨t,v,y⟩ := ih (h.step _ o l).1 g
    rw [Nat.succ_mul,Nat.add_comm]
    exact ⟨t,v,chain change y⟩

omit [DecidableEq V] in
theorem levels (size : U.length ≤ N) : rounds U.length + 1 ≤ 31*scale N 1 := by
  have := Contours.lg_mono (Nat.le_trans size (Nat.le_add_right N 2))
  rw [first_scale]; unfold rounds logScale; omega

omit [DecidableEq V] in
theorem cost (size : U.length ≤ N) : 2*toll U.length + 1 ≤ 14521*scale N 2 := by
  have d := Contours.lg_mono (Nat.le_trans size (Nat.le_add_right N 2))
  have g : rounds U.length ≤ 30*scale N 1 := by
    rw [first_scale]; unfold rounds logScale; omega
  have z := scale_mul g (show 2+8*rounds U.length ≤ 242*scale N 1 by
    have : 1 ≤ scale N 1 := by rw [first_scale]; unfold logScale; omega
    omega)
  have t : 1 ≤ scale N 2 := Nat.pow_pos (by unfold logScale; omega)
  change toll U.length ≤ 7260*scale N 2 at z
  omega

omit [DecidableEq V] in
theorem charges (size : U.length ≤ N) (rate : i+k ≤ bnd*scale N j)
    {a : Nat} (ed : a ≤ i*(2*toll U.length)) :
    a+k ≤ (bnd*14521)*scale N (j+2) := by
  apply Nat.le_trans _ (scale_mul rate (cost size))
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
  omega

end Reach.Pairs
