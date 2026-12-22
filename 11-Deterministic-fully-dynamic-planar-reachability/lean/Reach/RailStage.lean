module
public import Reach.RailPlanRun

@[expose] public section

/-! All level plans for one value of the height are constructed in total soft linear work. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

def LevelOK (S : Foil.Sheet) (T : Foil.Tags) (k : Nat) :=
  ∀ i ∈ nodes S (here S T k), Sound (here S T k) (prev S T k) (localRows S T k i)

theorem Base.sound [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (g : Base p d r u v j S T L H U W) (k) : LevelOK S T k := by
  intro i h
  refine ⟨g.usable h,?_⟩
  intro n m
  rw [sheet,show groupOf (localRows S T k i).reverse (prev S T k) n =
    groupOf S (layer S T (k-1)) n from g.dep_equal m]
  exact g.usable (g.dep_key m)

def stage (S T k) :=
  batch (assign (here S T k) S)
    (fun _ => plan (here S T k) (prev S T k) (decide (k=0)))

theorem at_stage (m : i ∈ nodes S (here S T k)) :
    (stage S T k).get i = some (record S T k i) := batch_get _ m

open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S C R : I → Foil.Sheet} {T : I → Foil.Tags} {t : I → Foil.Row} {b : I → Bool}
  {N M : I → Tree Nat} {x y i n k : I → Nat} {L : I → List Nat}

theorem make_stage (q : Quick Γ S) (s : Quick Γ (fun i => here (S i) (T i) (k i)))
    (m : Quick Γ (fun i => prev (S i) (T i) (k i))) (y : Quick Γ k)
    (l : bounded Γ.size (fun i => (S i).length)) (u : ∀ i, LevelOK (S i) (T i) (k i)) :
    Makes Γ (fun i => stage (S i) (T i) (k i)) (fun i => (S i).length) := by
  apply (make_assign s q).join
  intro J Δ π p t
  apply (t.batch (op:=fun j _ => plan (here (S (π j)) (T (π j)) (k (π j)))
    (prev (S (π j)) (T (π j)) (k (π j))) (decide (k (π j)=0))) ?_).relax (by intro; simp [assign])
  intro K Ω ρ x e h a v
  have g := p.compose e
  exact make_plan (g.get s) (g.get m) ((g.get y).eqNat (constant _ 0)) v
    ((g.small l).le (fun _ => group_bound ..)) (fun _ => u _ _ (h _))

end Reach.Rails
