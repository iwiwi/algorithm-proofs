module
public import Reach.RailInstructions

@[expose] public section

/-! Exact repair at every height on numerical level tables. The control flow does not use any of the erased surface witnesses. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
  {R C : Foil.Sheet} {o : F → F} {h : Base p d r u v j S T L H U W}

noncomputable section
def empty : Sweeps.Mesh := (([],[]),([],[]))
def build (S : Foil.Sheet) (T : Foil.Tags) (f : Signal Nat) : Nat → Nat → Sweeps.Mesh
  | 0,i => Weld.merge (page S T 0 i) f (task (record S T 0 i) (fun _ => empty))
  | k+1,i => Weld.merge (page S T (k+1) i) f (task (record S T (k+1) i) (build S T f k))

def job (S T f k i) := task (record S T k i) (build S T f (k-1))

theorem unfold_build (S T f k i) :
    build S T f k i = Weld.merge (page S T k i) f (job S T f k i) := by
  cases k with
  | zero =>
    have e : (record S T 0 i).2.2 = [] := by simp [record,plan]
    rw [build,job,task,task,e,List.map_nil,List.map_nil]
  | succ k => rw [build,job,Nat.add_sub_cancel]

def Verified (S : Foil.Sheet) (T : Foil.Tags) (f : Signal Nat) (k i : Nat) : Prop :=
  ∃ G T', Weld.Valid (page S T k i) f (job S T f k i) G T'

variable {D : PredV (Dart (Rail E))} {f : Signal Nat}
namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

theorem repair (m : i ∈ nodes S (here S T k)) (b : Weld.Enabled (dart j) D f)
    {Q : Nat → Sweeps.Mesh} (c : ∀ n ∈ children S T k i, summary p v j u D S T (k-1) n (Q n)) :
    Weld.Valid (page S T k i) f (task (record S T k i) Q)
      (physical p v j u D S T k i) (loc p v j S T k i) := by
  obtain ⟨o,h⟩ := g.atlas m
  have sub (x : Child S T k i) := g.atlas (g.dep_key (child_dep x.property))
  exact Weld.updated (Z:=fun x : Child S T k i => page S T (k-1) x.val)
    (R:=fun x => Q x.val) (o:=fun x => (sub x).choose)
    h (zones _ _ _ _) b (g.partition _ _) g.cards (g.entries Q)
    (fun x => (sub x).choose_spec) (fun x => c _ x.property)

theorem checked (m : i ∈ nodes S (here S T k)) (b : Weld.Enabled (dart j) D f) :
    Weld.Valid (page S T k i) f (job S T f k i)
      (physical p v j u D S T k i) (loc p v j S T k i) := by
  induction k generalizing i with
  | zero => exact g.repair m b (fun _ q => False.elim (by simp [children] at q))
  | succ k ih =>
    apply g.repair m b
    intro n q
    change summary _ _ _ _ _ _ _ k _ (build S T f k n)
    rw [unfold_build]
    exact (ih (g.dep_key (child_dep q))).holds

theorem done (m : i ∈ nodes S (here S T k)) (b : Weld.Enabled (dart j) D f) :
    summary p v j u D S T k i (build S T f k i) := by
  rw [unfold_build]; exact (g.checked m b).holds

theorem verified (m : i ∈ nodes S (here S T k)) (f : Signal Nat) :
    Verified S T f k i :=
  ⟨_,_,g.checked (D:=fun x => f (dart j x) = true) m (fun _ => Iff.rfl)⟩

end Base
end

end Reach.Rails
