module
public import Reach.RootRotation

@[expose] public section

/-! The static output uses only two dictionaries. The correctness interface has no DFS, sign or rank premises. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
variable {W : List Nat}
noncomputable section

abbrev Atlas := Tree Nat × Tree Call

def successor (E : Wave.Arcs) (T : Tree Nat) (k : Rank) :=
  readNext T k (circles E T k)

def atlas (E : Wave.Arcs) (W : List Nat) : Atlas :=
  let A := visit E W
  let T := owners A E W
  let k := times A E (again A E W)
  (T,rotations A E (successor E T k))

def atPart (E : Wave.Arcs) (x : Nat) := onSet (plain E) (Path (Wave.arc E) x)

structure Correct (E : Wave.Arcs) (W : List Nat) (T : Atlas) : Prop where
  part : ∀ x ∈ W, ∀ y ∈ W, owner T.1 x = owner T.1 y ↔ Path (Wave.arc E) x y
  surface : ∀ x y, plain E x y → ∃ d : Drawing (atPart E x), presentDrawing T.2 d

namespace Input
variable (d : Input E W)
include d

theorem component_path (t : Root (visit E W) r) (k : anc (visit E W) r x) :
    Path (Wave.arc E) x y ↔ anc (visit E W) r y :=
  ⟨fun l => d.first.propagated t ((d.first.connects k).trans l),
    fun l => (d.first.wood_link k l).expand fun _ _ e => Path.edge (d.first.wood_sub e).2.2.1⟩

theorem correct (p : allowed (plain E)) : Correct E W (atlas E W) := by
  constructor
  · intro x h y m
    obtain ⟨r,t,k⟩ := d.first.root_at (seeded E h)
    change owner (owners (visit E W) E W) x = owner (owners (visit E W) E W) y ↔ _
    rw [(d.member t (seeded E h)).mpr k,eq_comm,d.member t (seeded E m),d.component_path t k]
  intro x y h
  obtain ⟨r,t,k⟩ := d.first.root_at (d.first.source h.1)
  have q : atPart E x = localG (visit E W) E r := by
    unfold atPart localG
    rw [show Path (Wave.arc E) x = anc (visit E W) r from
      funext fun _ => propext (d.component_path t k)]
  rw [q]
  exact d.second.draw p d.sorted t (d.routes t _) ⟨(x,y),k,d.first.closed t k h.1,h⟩

end Input

end

end Reach.DF
