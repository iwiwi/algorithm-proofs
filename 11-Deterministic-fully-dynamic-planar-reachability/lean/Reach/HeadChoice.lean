module
public import Reach.LightClass

@[expose] public section

/-! List heads as charged defaults. These give a reproducible choice among duplicate witnesses. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

variable {L : I → List X}

theorem Quick.headD (q : Quick Γ L) (v : Quick Γ f) :
    Quick Γ (fun i => (L i).headD (f i)) := by
  apply q.listCases
  · intro J Δ π l e
    exact (l.get v).congr (by intro i; rw [e]; rfl)
  intro J Δ π x r l h t u
  exact t.congr (by intro i; rw [h]; rfl)

theorem Quick.top (q : Quick Γ L) : Quick Γ (fun i => (L i).head?) := by
  apply q.listCases
  · intro J Δ π l e
    exact (missing _).congr (by intro i; rw [e]; rfl)
  intro J Δ π x r l h t u
  exact t.some.congr (by intro i; rw [h]; rfl)

omit [Store X] in
theorem headD_member {x : X} {l : List X} (a : x ∈ l) (v : X) : l.headD v ∈ l := by
  cases l
  · cases a
  exact .head _

omit [Store X] in
theorem bucket_length {L : List (Nat × X)} (x : Nat) :
    ((group L).bucket x).length ≤ L.length := by
  rw [bucket_group,List.length_reverse,outgoing,List.length_map]
  exact List.length_filter_le ..

theorem Quick.total_length {U : I → List (List X)} (q : Quick Γ U)
    (v : bounded Γ.size fun i => (U i).flatten.length) :
    Makes Γ (fun i => (U i).map List.length)
      (fun i => (U i).flatten.length + (U i).length) := by
  have g := q.thread (op:=fun _ => List.length) (w:=fun _ => List.length) (by
    intro J Δ π x p m e
    apply e.length
    apply (p.small v).le
    intro i
    obtain ⟨a,b,h⟩ := List.mem_iff_append.mp (m i)
    rw [h,List.flatten_append,List.flatten_cons,List.length_append,List.length_append]
    omega)
  exact g.relax (by intro i; simp [tally,List.length_flatten])

end Reach.Alg
