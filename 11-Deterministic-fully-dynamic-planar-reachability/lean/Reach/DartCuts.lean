module
public import Reach.CableHelly

@[expose] public section

/-! Choose one break in a permutation cycle. The remaining steps link all its entries. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

noncomputable def pick {Y : Type} (f : X → Y) (x : X) : X :=
  Classical.choose (show ∃ z, f z = f x from ⟨x,rfl⟩)

theorem pick_eq {Y : Type} (f : X → Y) (x : X) : f (pick f x) = f x :=
  Classical.choose_spec (show ∃ z, f z = f x from ⟨x,rfl⟩)

theorem pick_congr {Y : Type} {f : X → Y} : pick f x = pick f y ↔ f x = f y := by
  constructor
  · intro t
    exact (pick_eq f x).symm.trans ((congrArg f t).trans (pick_eq f y))
  intro t
  unfold pick
  simp only [t]

def marked (u : X → X) : PredV X := fun x => u x = x

theorem pick_fixed {Y : Type} (f : X → Y) (x : X) : marked (pick f) (pick f x) :=
  pick_congr.mpr (pick_eq _ _)

theorem mark_count [Listed X] {Y : Type} (f : X → Y) : size (marked (pick f)) = parts f := by
  have k : size (marked (pick f)) = parts (pick f) := by
    apply size_ext
    exact fun x => ⟨fun e => ⟨x,e⟩,fun ⟨y,e⟩ => e ▸ pick_fixed f y⟩
  exact k.trans (parts_eq fun _ _ => pick_congr)

variable {u : X → X} {N : Rel X}

theorem around (h : Orbit u x y) (Q : X → Prop) (a : Q x)
    (next : ∀ z, Orbit u x z → Q z → Q (u z)) : Q y := by
  induction h with
  | nil => exact a
  | step t e ih => exact (show u _ = _ from e) ▸ next _ t ih

theorem skip_self [Listed X] (i : Inject u) (b : X) (Q : X → Prop) (a : Q (u b))
    (next : ∀ z, Orbit u b z → z ≠ b → Q z → Q (u z)) : Q b := by
  apply around (orb_rev i (orbit_edge u b)) Q a
  intro z h q
  by_cases e : z = b
  · exact e ▸ a
  exact next z ((orbit_edge _ _).trans h) e q

theorem open_ring [Listed X] (i : Inject u) (p : Orbit u x y)
    (sym : ∀ ⦃a b⦄, N a b → N b a)
    (next : ∀ z, Orbit u x z → ¬marked (pick (Orbit u)) z → N z (u z)) :
    Path N x y := by
  apply around p (Path N x) .nil
  intro z h q
  by_cases m : marked (pick (Orbit u)) z
  · refine q.trans (back sym (skip_self i z (Path N (u z)) .nil ?_))
    intro b t e k
    exact k.step (next b (h.trans t) (fun f => e (f.symm.trans
      ((pick_congr.mpr ((orb_eq i).mpr (orb_rev i t))).trans m))))
  exact q.step (next z h m)

end Reach.Paths
