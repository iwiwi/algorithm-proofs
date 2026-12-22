module
public import Reach.CircleRun

@[expose] public section

/-! One simultaneous search labels every visited vertex with its component root. This also handles singleton components. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
variable {W : List Nat}
noncomputable section

def sources (A : State) (W : List Nat) := roots (start A W)
def owners (A : State) (E : Wave.Arcs) (W : List Nat) := Wave.search E (sources A W)
def owner (T : Tree Nat) (x : Nat) := (T.get x).getD 0

theorem source_iff (E : Wave.Arcs) (W : List Nat) :
    (x,y) ∈ sources (visit E W) W ↔ Root (visit E W) x ∧ x=y := by
  simp [sources,roots,start_iff]; grind

namespace View
variable (g : View A E)
include g

theorem propagated (t : Root A r) (p : Path (Wave.arc E) r x) : anc A r x := by
  induction p with
  | nil => exact g.refl t.1
  | step _ m ih => exact g.closed t ih m

theorem connects (h : anc A r x) : Path (Wave.arc E) r x :=
  (g.wood_route h).expand fun _ _ d => Path.edge (g.wood_sub d).2.2.1

end View

namespace Input
variable (d : Input E W)
include d

theorem label (t : Root (visit E W) r) (k : anc (visit E W) r x) :
    (owners (visit E W) E W).get x = some r := by
  have m := Wave.search_reached ((source_iff E W).mpr ⟨t,rfl⟩) (d.first.connects k)
  obtain ⟨v,e⟩ := Option.isSome_iff_exists.mp m
  obtain ⟨u,a,p⟩ := Wave.search_sound e
  obtain ⟨b,rfl⟩ := (source_iff E W).mp a
  rw [←d.first.unique_root b t (d.first.propagated b p) k]
  exact e

theorem member (t : Root (visit E W) r) (p : has (visit E W) x) :
    owner (owners (visit E W) E W) x = r ↔ anc (visit E W) r x := by
  obtain ⟨s,u,k⟩ := d.first.root_at p
  unfold owner
  rw [d.label u k,Option.getD_some]
  exact ⟨fun l => l ▸ k,fun a => d.first.unique_root u t k a⟩

end Input

end

end Reach.DF
