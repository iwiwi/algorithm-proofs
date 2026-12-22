module
public import Reach.ChaseRun

@[expose] public section

/-! Computing a cycle from one chosen departure, and transferring named cycles along an injective representation. -/
namespace Reach.Chase
open Tape Alg Word
variable {X Y I J K : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {f : Nat → Nat} {x y z i j k n : Nat} {L R : List Nat}
variable {f : I → Nat → Nat} {x y t : I → Nat} {L : I → List Nat}

theorem tail_until {u : Nat → Nat} {x : Nat} {l : List Nat} (h : Ring u x l) :
    Until u (u x) x l.tail ∧ l = x :: l.tail := by
  cases l with
  | nil => exact False.elim (by simpa using h.start)
  | cons y L =>
    obtain ⟨rfl,t⟩ := step_line h.line
    exact ⟨⟨t,rfl,fun _ m e => (List.nodup_cons.mp h.once).1 (e ▸ m)⟩,rfl⟩

theorem run_circle (h : Access Γ f) (u : Quick Γ x) (b : bounded Γ.size L)
    (e : ∀ i, Ring (f i) (x i) (L i)) :
    Makes Γ L (fun i => (L i).length) := by
  have t := run h (h.atArg u) u (b.subset (U:=fun i => (L i).tail)
    (by intro i; change (L i).tail ⊆ L i; cases L i <;> simp)) (fun i => (tail_until (e i)).1)
  apply (t.relax (b:=fun i => (L i).length) (by intro; simp)).join
  intro J Δ π p k
  exact (((p.get u).cons k).congr (fun i => (tail_until (e _)).2.symm)).cost _

variable {F : X → X} {G : Y → Y} {j : X → Y} {a b : X} {w : List X}

theorem line_map (d : Line F a b w) (e : ∀ x ∈ w, G (j x) = j (F x)) :
    Line G (j a) (j b) (w.map j) := by
  induction d with
  | stop => exact .stop _
  | go d ih =>
    apply Line.go
    rw [e _ (.head _)]
    exact ih (fun _ m => e _ (.tail _ m))

theorem ring_map (d : Ring F a w) (h : Flux.Inject j) (e : ∀ x ∈ w, G (j x) = j (F x)) :
    Ring G (j a) (w.map j) :=
  ⟨line_map d.line e,List.mem_map_of_mem d.start,map_nd d.once (fun _ _ _ _ e => h e)⟩

end Reach.Chase
