module
public import Reach.RoundValid

@[expose] public section

/-! A uniform logarithmic depth even for small components. The top part contains the entire connected support. -/
namespace Reach.Bracket
open Flux Tape Thirds Pairs Alg
variable {V E : Type} {p : Ends V E} {r : Dart E → Dart E} {u : E → Nat} {v : V → Nat}
  {j : Dart E → Nat} {S : Foil.Sheet} {T : Foil.Tags} {L : List E} {U : List V}
  {B C : V → VertexTree V} {N M : Tree Nat} {x y z : V} {e b : E} {m : PredV E} {k i n : Nat}

def depth (n : Nat) := 30*((digits n).length + 1)

theorem digits_cover (n : Nat) : n+1 < 2^((digits n).length+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [digits]; decide
    | succ n =>
      rw [digits,List.length_append,List.length_singleton,Nat.pow_succ]
      have := ih (n/2) (by omega)
      omega

theorem universe_le (t : Foil.Table p r u v j S) (c : covers p) (a : Universe U) :
    U.length ≤ S.length := by
  have b : U.map v ⊆ S.map (fun x => (Foil.out x).1) := by
    intro i m
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨q,rfl⟩ := c x
    exact List.mem_map.mpr ⟨_,t.row q,rfl⟩
  simpa using RingCode.list_le (map_nd a.unique (fun _ _ _ _ e => t.vertex e)) b

variable [DecidableEq V]

theorem vanishes (h : Run p L (Base V) (depth n) B) (q : Pool p L U)
    (l : U.length ≤ n) : live p L B = [] := by
  have u := h.blocks q (base _ _)
  have b := active_count q.all (live_nd q.once) ((base p L).projected q.tree)
  have w := List.length_filter_le (alive (qends p (Base V)) (live p L (Base V))) U
  have r := digits_cover n
  apply List.length_eq_zero_iff.mp
  apply Classical.byContradiction
  intro g
  have d := Nat.mul_le_mul_left (2^((digits n).length+1)) (show 1 ≤ (live p L B).length by omega)
  rw [Nat.mul_one] at d
  omega

theorem single_root (h : live p L B = []) (a : ∀ x y, Path (links p (member L)) x y)
    (x y : V) : rep B x = rep B y := by
  apply path_const _ _ (a x y)
  rintro x y ⟨e,m,j⟩
  have b : rep B (p e).1 = rep B (p e).2 := by
    apply Classical.byContradiction
    intro k
    have q : e ∈ live p L B := in_live.mpr ⟨m,k⟩
    rw [h] at q; cases q
  rcases j with j|j <;> rw [j] at b
  · exact b
  exact b.symm

theorem extend_run (a : Run p L (Base V) i B) (t : full p L B m) :
    Run p L (Base V) (i+1) (contract p B m) := by
  suffices ∀ {D C : V → VertexTree V} {l}, Run p L D l C → ∀ {m}, full p L C m →
      Run p L D (l+1) (contract p C m) from this a t
  intro D C l h
  induction h with
  | stop => exact fun w => .more w (.stop _)
  | more a _ ih => exact fun w => .more a (ih w)

end Reach.Bracket
