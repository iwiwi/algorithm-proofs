module

public import Interval.PhysStage

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

def opening (w : Params) (xs : Pool τ.T) : Operation τ :=
  let a := setup w xs
  let b := construct w none a.value.1 [] xs (.empty _)
  let m := save b.mem (w.w+1) b.value.out .nil
  ⟨m.mem,⟨⟨a.value.1,m.value,a.value.2⟩,1+b.value.heap⟩,
    call (a.code ⋄ .hold xs.length b.code)⟩

def resetting (w : Params) (g : Heap τ) (u : Control τ) : Operation τ :=
  let a := collect g (g.length+1) u.stack
  let b := opening w a.value
  ⟨b.mem,b.value,call (a.code ⋄ b.code)⟩

def refreshing (g : Heap τ) (u : Control τ) : Operation τ :=
  let a := evacuating u.tree g [] (g.length+1) u.stack
  ⟨a.mem,⟨⟨u.tree,a.value.out,u.slots⟩,a.value.heap⟩,a.code⟩

variable {w : Params} {g : Heap τ} {p : Control τ} {s : Core τ} {X : Times τ}
  {xs : Pool τ.T} {age c : Nat}

theorem opening_ok (small : Narrow w) (len : xs.length ≤ w.n) (xsKey : Keys w.n xs) :
    Runs (boundFor w.n) w.n [] (opening w xs) (Eval.opening w xs) := by
  have le : leaves (setup w xs).value.1 ≤ boundFor w.n := by
    rw [leaves,(setup_ok w xs).eq]
    dsimp only
    rw [initial_size,boundFor]
    omega
  have rank : w.w+1 ≤ boundFor w.n := by
    have := narrow_line small
    unfold line boundFor at *
    omega
  have v := construct_ok w none (clean_empty _) (lim _) le
    (BaseRep.empty _) (Columns.empty _) xsKey
  obtain ⟨u,z⟩ := save_ok v.grow.clean (lim _) rank v.root v.bound .nilF
  simp only [opening,Eval.opening]
  exact ⟨(v.grow.add u).le (by dsimp only; omega),⟨rfl,rfl,z,⟨v.bound,trivial⟩⟩,
    by simp only [v.heap],by simp only [v.code]⟩

theorem refreshing_ok (ok : Clean (boundFor w.n) g) (rep : Represents w.n g p s)
    (act : Active w X age s xs c) (young : age ≤ w.n) :
    Runs (boundFor w.n) w.n [] (refreshing g p) (Eval.refreshing s) := by
  have a := evacuating_ok ok (clean_empty _) (lim _) (live_leaves act young)
    rep.root rep.boards (ample rep.root)
  simp only [refreshing,Eval.refreshing,rep.tree,rep.slots]
  exact ⟨a.grow,⟨rfl,rfl,a.root,a.bound⟩,a.heap,a.code⟩

theorem resetting_ok (ok : Clean (boundFor w.n) g) (small : Narrow w)
    (rep : Represents w.n g p s) (act : Active w X age s xs c) (young : age ≤ w.n) :
    Runs (boundFor w.n) w.n [] (resetting w g p) (Eval.resetting w s) := by
  obtain ⟨_,_,chain,_⟩ := act.ledger
  have items := (collect_ok (from_chain chain (act.short young))).eq
  have len := Nat.le_trans (Nat.le_of_eq act.contents.length_eq) act.valid.2.1
  have keys : Keys w.n (members s.frames) :=
    fun i hi => act.valid.2.2 i (act.contents.subset hi)
  have b := opening_ok small len keys
  simp only [resetting,Eval.resetting,collect_eq ok rep.root (ample rep.root),items]
  exact ⟨b.grow,b.out,b.heap,by simp only [b.code]⟩

end Phys
end Interval.Live
