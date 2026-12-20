module

public import Interval.PhysTheorem

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

/-- Permanent token fields include the tombstones of every used
slot since the epoch began. -/
def Tokens (n : Nat) (t : Tree τ) :=
  ∀ i ∈ t.elements, i.role = 0 ∧ i.slot < n

def Entries (n : Nat) : Slots τ → Prop
  | .nil | .item none => True
  | .item (some i) => i.key < n
  | .fork l r => Entries n l ∧ Entries n r

structure HostFields (n : Nat) (s : Core τ) : Prop where
  tokens : Tokens n s.tree
  entries : Entries n s.slots

variable {w : Params} {s : Core τ} {u : Store τ} {xs : Pool τ.T}
  {n age c : Nat} {X : Times τ} {q : Slots τ} {d : Edit τ.T}

theorem Entries.left (a : Entries n q) : Entries n q.left := by
  cases q with
  | fork => exact a.1
  | _ => trivial

theorem Entries.right (a : Entries n q) : Entries n q.right := by
  cases q with
  | fork => exact a.2
  | _ => trivial

theorem Entries.set (a : Entries n q) (v : Option (Job τ.T))
    (key : ∀ i, v = some i → i.key < n) (depth k : Nat) : Entries n (q.set v depth k) := by
  induction depth generalizing q k with
  | zero =>
    cases v with
    | none => trivial
    | some i => exact key i rfl
  | succ d ih =>
    rw [Slots.set]
    split
    · exact ⟨ih a.left _,a.right⟩
    · exact ⟨a.left,ih a.right _⟩

theorem Entries.dict (a : Keys n xs) (w : Params) : Entries n (dictionary w xs) := by
  induction xs with
  | nil => trivial
  | cons i is ih =>
    have q := ih (fun x e => a x (List.mem_cons_of_mem _ e))
    refine q.set _ ?_ _ _
    intro x e
    rw [← Option.some.inj e]
    exact a i (List.mem_cons_self ..)

theorem HostFields.first (a : Keys w.n xs) : HostFields w.n (beginEpoch w xs).core := by
  have size : ((arrange xs).map finish).length = xs.length := by
    rw [List.length_map,(arrange_perm _).length_eq]
  have e : (Direct.initial xs).Exact ((arrange xs).map finish) :=
    Tree.median_exact (Nat.le_of_eq size)
  refine ⟨?_,Entries.dict a w⟩
  change Tokens w.n (Direct.initial xs)
  intro x mem
  rw [e.2.1] at mem
  obtain ⟨i,ri,rfl⟩ := List.mem_map.mp mem
  exact ⟨rfl,a i ((arrange_perm _).subset ri)⟩

theorem HostFields.stage (f : HostFields w.n s) (a : Active w X age s xs c)
    (edit : Legal w.n xs d) : HostFields w.n (Live.stage w s d).core := by
  cases d with
  | put i =>
    obtain ⟨_,_,chain,_⟩ := a.ledger
    have g := Tree.insert_good (finish i) a.balanced chain.zone.axis.order
    constructor
    · intro x mem
      rcases (g.has x).mp mem with rfl | old
      · exact ⟨rfl,edit.1⟩
      · exact f.tokens x old
    · exact f.entries.set (some i) (by intro j e; rw [← Option.some.inj e]; exact edit.1) _ _
  | del k =>
    rw [Live.stage]
    split
    · exact f
    · exact ⟨f.tokens,f.entries.set none (by simp) _ _⟩

theorem HostFields.advance {es : List (Edit τ.T)} (f : HostFields w.n u.core)
    (i : Invariant w u xs (d::es) c) (tight : Narrow w) (legal : Legal w.n xs d) :
    HostFields w.n (Live.advance w u d).state.core := by
  obtain ⟨_,_,world,plan,a,_⟩ := i.ledger
  have old := f.stage a legal
  obtain ⟨_,_,_,mid,_⟩ := Live.stage_ok world tight a i.young legal (plan.next i.young).1
  have items : Keys w.n (members (Live.stage w u.core d).core.frames) :=
    fun j mem => mid.valid.2.2 j (mid.contents.subset mem)
  simp only [Live.advance,close]
  split
  · split <;> exact ⟨old.tokens,old.entries⟩
  · exact HostFields.first (w:=w) items

end Phys
end Interval.Live
