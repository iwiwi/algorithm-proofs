module
public import Reach.Rollup

@[expose] public section

/-! The recursive certificate invariant. This is a well-formedness
judgment on a proposed hierarchy, with leaves, already retained records,
and arbitrary positive-height compositions using the traces. -/
namespace Reach.Ribbons
open Flux Words Signs Contours
variable {E : Type}

inductive Built (p : Ends Nat E) : Record E → Prop where
  | existing {d out} : Holds p d out → Built p d
  | leaf {c : Frame Nat} {T : PredV Nat} {L : List E} {base}
      {XW : List (List E)} {R : Rel Nat} {K hidden} :
      Disk c T p L XW → InGraph R p L → (∀ x, T x → x < base) →
      Built p ⟨L,R,T,base,total c,false,hidden,K⟩
  | disk {I H X F B : Type} [DecidableEq X]
      {g : Trace I H X F B} {r : Route g} {u : Splice r E}
      {L : List E} {a : Partition u L} {A : I → PredV Nat} {M : B → Rel Nat}
      {child : I → Record E} {U T : PredV Nat} {base}
      {c : Frame Nat} {XW : List (List E)} {K hidden} :
      Stage p a A M child U T base → (∀ i, Built p (child i)) →
      Disk c T p L XW → Built p ⟨L,parent child M,T,base,total c,false,hidden,K⟩
  | both {I H X F B : Type} [DecidableEq I] [DecidableEq X] [DecidableEq F]
      {g : Trace I H X F B} {r : Route g} {u : Splice r E}
      {L : List E} {a : Partition u L} {A : I → PredV Nat} {M : B → Rel Nat}
      {child : I → Record E} {U T : PredV Nat} {base} {c : Frame Nat}
      {d : Ends F E} {f : Bool → F} {q : F → List E} {W : List F} {b K} :
      Stage p a A M child U T base → (∀ i, Built p (child i)) →
      Plane p d L → Chart c T p d L f W q b K →
      Expansion u q K → (∀ j, ∃ x, g.face x = f j) →
      Built p ⟨L,parent child M,T,base,total c,true,W.map q,K⟩

variable [DecidableEq E] {p : Ends Nat E} {d : Record E}

theorem realize (tree : Built p d) : ∃ out, Holds p d out := by
  induction tree with
  | existing h => exact ⟨_,h⟩
  | leaf z e f => exact start_disk z e f _ _
  | disk stage _ chart ih =>
    exact one stage (fun i => Classical.choose_spec (ih i)) chart _ _
  | both stage _ pl chart exp exposed ih =>
    exact two stage (fun i => Classical.choose_spec (ih i)) pl chart exp exposed

theorem rows (tree : Built p d) :
    ∃ out, out.length ≤ budget d.size ∧ limited d.T d.base d.size out ∧
      ∀ x y, d.T x → d.T y → (Path d.D x y ↔ Path (plain (graph out)) x y) := by
  obtain ⟨_,h⟩ := realize tree
  exact ⟨_,h.length,h.labels,ordinary h⟩

end Reach.Ribbons
