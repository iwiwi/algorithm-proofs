module
public import Reach.PatchSet

@[expose] public section

/-! One online transition on a high-degree component. Old layers
can have different vertex, edge and face types. -/
namespace Reach.Ports
open Flux Tape Thirds Naming Cost Model
open Classical
variable {n : Nat} {c d : Component n} {T : Places} {D : PredV Nat} {old bank : Cache}
    {g : c.Alloc} {h : d.Alloc} {v : c.Tree} {z : d.Tree}

namespace Component
variable {scope : Signal Nat} {H cst e k : Nat} {X A : Type} {P : Ends X A}
    {state : Patch.Live A} {i : d.ports → X} {j : d.f.Edge → A}

theorem Current.advance (u : Current P state d i j z H)
    (l : Compatible d D scope old bank) (m : Budget D k)
    (bill : edits old (d.shape z) + k ≤ cst*scale (6*n) e) :
    ∃ h, d.Result z h bank H cst e := by
  obtain ⟨h,w,t⟩ := l.places
  exact ⟨h,u.recover w l.library.1 m t bill⟩

theorem Current.update (u : Current P state d i j z H) (l : c.Saved v g)
    {turn : Signal c.ports} (op : Edit c.f.ends d.f.ends c.f.rot d.f.rot
      (c.f.dir c.M) (d.f.dir d.M) c.a d.a D turn) (m : Budget D k)
    (bill : edits (c.trace v) (d.shape z) + k ≤ cst*scale (6*n) e) :
    ∃ h, d.Result z h l.info.bank H cst e :=
  u.advance (.one l op) m bill

theorem Current.onSplice (u : Current P state d i j z H) (l : c.Saved v g)
    {turn : Signal c.ports} (op : Splice c.f d.f c.M d.M c.a d.a D turn)
    (m : Budget D k) (bill : edits (c.trace v) (d.shape z) + k ≤ cst*scale (6*n) e) :
    ∃ h, d.Result z h l.info.bank H cst e :=
  u.update l (op.edit c.inject d.inject) m bill

theorem Current.onInsertion (u : Current P state d i j z H) (l : c.Saved v g)
    {w : c.ports → d.ports} {y : d.E} (op : OneArc c.f d.f c.M d.M c.a d.a w y)
    (bill : edits (c.trace v) (d.shape z) + 6 ≤ cst*scale (6*n) e) :
    ∃ h, d.Result z h l.info.bank H cst e := by
  obtain ⟨D,t,_,a,_⟩ := op.patches c.inject d.inject
  exact u.update l a t bill

theorem Current.onDeletion (u : Current P state d i j z H) (l : c.Saved v g)
    {w : d.ports → c.ports} {y : c.E} (op : OneArc d.f c.f d.M c.M d.a c.a w y)
    (bill : edits (c.trace v) (d.shape z) + 6 ≤ cst*scale (6*n) e) :
    ∃ h, d.Result z h l.info.bank H cst e := by
  obtain ⟨D,t,_,_,a⟩ := op.patches d.inject c.inject
  exact u.update l a t bill

end Component
end Reach.Ports
