module

public import Interval.LiveEpochEval

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Eval

/-- Count the spatial records themselves, independently of the size
cached in each one. Empty children are inline. -/
def vertices : Tree τ → Nat
  | .empty => 0
  | .node _ _ l r => vertices l + 1 + vertices r

def outsideCore (u : Core τ) := vertices u.tree + nodes u.slots

theorem vertices_length (t : Tree τ) : vertices t = t.elements.length := by
  induction t with
  | empty => rfl
  | node _ x l r il ir =>
    simp only [vertices,Tree.elements,List.length_append,List.length_cons,il,ir]
    omega

theorem vertices_size {t : Tree τ} (a : t.balanced) : vertices t = t.size :=
  (vertices_length t).trans a.length

theorem dictionary_nodes (w : Params) (xs : Pool τ.T) :
    nodes (dictionary w xs) ≤ line w * xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    have := ((dictionary_shape w xs).update i.key (some i)).2.2
    rw [dictionary,List.length_cons,Nat.mul_succ]
    unfold line at *
    omega

theorem initial_size (xs : Pool τ.T) : vertices (initial xs) = xs.length := by
  have a : ((arrange xs).map finish).length = xs.length := by
    rw [List.length_map,(arrange_perm xs).length_eq]
  have e := Tree.median_exact (d:=xs.length) (Nat.le_of_eq a)
  exact (vertices_size e.1).trans ((Tree.exact_size e).trans a)

theorem host_init (w : Params) (xs : Pool τ.T) :
    outsideCore (beginEpoch w xs).core ≤ (beginEpoch w xs).work := by
  have v := initial_size xs
  have := dictionary_nodes w xs
  unfold initial at v
  simp only [outsideCore,beginEpoch,v,Meter.setup]
  omega

theorem host_reset (w : Params) (u : Core τ) :
    outsideCore (reset w u).core ≤ (reset w u).work :=
  Nat.le_trans (host_init w (members u.frames)) (Nat.le_add_left ..)

variable {w : Params} {s : Store τ} {u : Core τ} {X : Times τ} {xs : Pool τ.T}
  {age c : Nat} {e : Edit τ.T}

def hostCap (w : Params) := 2*w.n + 2*2^w.w

theorem host_bound (a : Active w X age u xs c) (young : age ≤ w.n)
    (shape : Shape w.w u.slots) :
    outsideCore u ≤ hostCap w := by
  have := a.size
  have := shape.nodes_le
  rw [outsideCore,vertices_size a.balanced,hostCap]
  omega

theorem host_stage (a : Active w X age u xs c) (shape : Shape w.w u.slots)
    (e : Edit τ.T) :
    outsideCore (stage w u e).core ≤ outsideCore u + (stage w u e).work := by
  have gain := (shape_stage shape e).2.2
  cases e with
  | put i =>
    obtain ⟨_,_,chain,_⟩ := a.ledger
    have g := Tree.insert_good (finish i) a.balanced chain.zone.axis.order
    simp only [outsideCore,stage,put,finishStage,vertices_size g.shape,
      vertices_size a.balanced,g.size,Meter.putPrice] at gain ⊢
    omega
  | del k =>
    rw [stage] at gain ⊢
    split at gain
    · exact Nat.le_add_right ..
    · simp only [del,finishStage,outsideCore] at gain ⊢
      omega

/-- Individual retirements at insertion were included in route.
At rollover the entire old spatial tree and slot trie can die. -/
def oldHost (w : Params) (s : Store τ) (e : Edit τ.T) : Nat :=
  if s.age+1 < w.n then 0 else outsideCore (stage w s.core e).core

theorem host_step {es : List (Edit τ.T)} (a : Invariant w s xs es c)
    (shape : Shape w.w s.core.slots) (e : Edit τ.T) :
    outsideCore (advance w s e).state.core + oldHost w s e ≤
      outsideCore s.core + (advance w s e).work := by
  obtain ⟨_,_,_,_,act,_⟩ := a.ledger
  have b := host_stage act shape e
  have t := host_reset w (stage w s.core e).core
  simp only [advance,close,oldHost]
  split
  · split
    · simp only [finishResult]; omega
    · have same (v : Core τ) : outsideCore (refresh v).core = outsideCore v := rfl
      simp only [finishResult,same]; omega
  · simp only [finishResult]; omega

end Eval
end Interval.Live
