module

public import Interval.PhysPublication

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

variable {w : Params} {p : State τ} {s : Store τ} {u v : Transaction τ}
  {q : Operation τ} {X : Times τ} {xs : Pool τ.T} {c : Nat}

theorem settle_ok (a : Matches w.n p s) (small : Narrow w)
    (b : Executes (boundFor w.n) w.n p.mem q v) (fast : v.heap ≤ 2*v.work)
    (active : Active w X (s.age+1) v.core xs c) (young : s.age < w.n) :
    Published p.mem w v (during w s v) (settle w p q) (close w s v) ∧
    (settle w p q).code = (Eval.settle w s ⟨v.core,v.heap⟩).code := by
  simp only [settle,Eval.settle,during,replacement,close,a.age,a.seed,a.delta,b.heap]
  split
  · split
    · exact stay_ok a b fast
    · exact switch_ok a b fast (refreshing_ok b.grow.clean b.out active young)
        (Eval.refreshing_ok w v.core).eq (refresh_paid v.core) _
  · exact switch_ok a b fast (resetting_ok b.grow.clean small b.out active young)
      (Eval.resetting_ok active young).eq (reset_paid w v.core) _

def boot (b : Executes (boundFor w.n) w.n [] q (beginEpoch w xs)) :
    let v := beginEpoch w xs
    Cycle [] w v (reserveFor 0 v none) (openStore w xs) := by
  have a := b.grow.ext.size
  have price := start_paid w xs
  simp only [List.length_nil] at a
  exact ⟨b.arena,ordered_nil,⟨_,⟨_,b.out.root⟩,b.grow.clean.order,
    by simp only [openStore,finishResult,Store.live]; omega⟩,
    0,Or.inl ⟨rfl,rfl⟩,by simp only [reserveFor]; omega,
    by simp only [openStore,finishResult,reserveFor,Nat.zero_add],
    by simp only [List.length_nil,openStore,finishResult]; omega⟩

theorem install_ok (small : Narrow w) (valid : Valid w.n xs) :
    let v := beginEpoch w xs
    let q := opening w xs
    Published [] w v (reserveFor 0 v none) (install q 0 0) (openStore w xs) ∧
    (install q 0 0).code = (Eval.install 0 (Eval.opening w xs)).code ∧
    host q.value.out = outsideCore v.core := by
  have run := opening_ok small valid.2.1 valid.2.2
  have e := (Eval.opening_ok w xs valid.2.1).eq
  have b := run.execute (v:=beginEpoch w xs) e
  obtain ⟨yes,cost⟩ := answer_ok b 0 (beginEpoch w xs).heap 0 0 _ _ _ (boot b) rfl rfl
  simp only [install,Eval.install,b.heap,e]
  exact ⟨yes.recode rfl rfl,by simp only [wrap,cost,run.code],b.out.host⟩

end Phys
end Interval.Live
