module
public import Reach.Register

@[expose] public section

/-! Recovery on any nonempty-edge logical component. Resource
bounds use n before taking ports. -/
namespace Reach.Ports
open Flux Tape Thirds Naming Cost Model
open Classical
variable {n : Nat} {c d : Component n} {T : Places} {D : PredV Nat} {old bank : Cache}
    {g : c.Alloc} {h : d.Alloc} {v : c.Tree} {z : d.Tree}

namespace Component
variable {H cst e k : Nat} {X A : Type} {P : Ends X A} {state : Patch.Live A}
    {i : c.ports → X} {j : c.f.Edge → A}

def Ready (c : Component n) (v : c.Tree) (g : c.Alloc) (l : c.Saved v g) (H : Nat) :=
  l.info.height = v.height ∧ l.info.nodes + 1 = 4*c.L.length ∧
  bound n 1 1 (factorBytes H*4^3*6) 3 l.info.payload ∧
  ∃ rep : c.V → c.ports, (∀ x, site c.f.p (rep x) = x) ∧ ∀ x y,
    let u := fun z => c.address g (.inl (rep z))
    bound n 1 2 (2*speed H*4^4*6) 4 (l.info.service (c.read g) (u x) (u y)) ∧
    (l.info.evaluate (c.read g) (u x) (u y) = true ↔ Path c.logical x y)

def Written (c : Component n) (v : c.Tree) (g : c.Alloc) (l : c.Saved v g)
    (bank : Cache) (H cst e : Nat) :=
  ∃ f seen vol, Repair bank l.info f seen vol ∧
    bound n 1 2 (2*(1+H*cst*2400000)*4^(1+e+2)*6) (1+e+2) (seen+vol)

def Result (c : Component n) (v : c.Tree) (g : c.Alloc) (bank : Cache) (H cst e : Nat) :=
  ∃ l : c.Saved v g, c.Ready v g l H ∧ c.Written v g l bank H cst e

structure Current (P : Ends X A) (state : Patch.Live A) (c : Component n)
    (i : c.ports → X) (j : c.f.Edge → A) (v : c.Tree) (H : Nat) : Prop where
  runs : Patch.Recover P state (6*n)
  piece : Patch.Piece P state c.support i j
  valid : v.valid c.support (Patch.localTree state j)
  top : v.set = ones
  height : v.height+1 ≤ H*scale (6*n) 1

theorem Current.recover (u : Current P state c i j v H)
    (named : c.places g) (ok : Consistent old) (m : Budget D k)
    (access : c.Accept g old bank D)
    (bill : edits old (c.shape v) + k ≤ cst*scale (6*n) e) :
    c.Result v g bank H cst e := by
  rw [← c.shape_eq _ g] at bill
  have t := u.runs u.piece c.plane c.ordered c.loopless c.all c.regular c.order_size
    v u.valid u.top u.height (c.location named).1 (c.location named).2 ok
    (center_budget m) access bill
  obtain ⟨R,a,f,seen,vol,eq,trace,paid,tall,nodes,space,query⟩ := t
  let l : c.Saved v g := ⟨R,a,eq,named,⟨_,u.valid⟩,u.top⟩
  have size : 6*n ≤ 6*n := Nat.le_refl _
  rw [all_length] at nodes
  obtain ⟨rep,z⟩ := c.expand
  refine ⟨l,⟨tall,by change a.nodes + 1 = _; omega,rescale size (by decide) space,
    rep,z.identity,?_⟩,⟨_,_,_,trace,rescale size (by decide) paid⟩⟩
  intro x y
  have h := query (rep x) (rep y)
  exact ⟨rescale size (by decide) h.1,h.2.trans (z.iff x y).symm⟩

end Component
end Reach.Ports
