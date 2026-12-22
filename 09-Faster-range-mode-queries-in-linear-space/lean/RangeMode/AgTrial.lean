module

public import RangeMode.AgTwinEval

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed Deep Fringe Ladder Sweep

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {l x y : I → Nat} {m v b : I → Mem} {S : I → Deep.Mask}

theorem QueryRange.trial (h : QueryRange e a A l x y) (hm : Reader (e.showing l) m)
    (hb : Reader (e.showing l) b) (hv : Reader (e.showing l) v)
    (ha : ∀ i, Agrees ((a i).grid.size ((a i).common.P (A i))) (m i)
      ((a i).grid.writeEngine ((a i).common.P (A i))))
    (hf : ∀ i, Agrees (a i).grid.fixed (b i)
      ((a i).grid.filters ((a i).common.P (A i))))
    (hs : ∀ i, (a i).screen.Small (S i))
    (hc : ∀ i, Agrees (a i).screen.listSize (v i) ((a i).screen.codes (S i))) :
    Eval e (fun i => ((a i).grid.trial ((a i).common.P (A i)) (m i)
      (b i) (v i) (x i) (y i)).val) (fun i => (a i).B) := by
  let w i := (a i).grid.evaluate ((a i).common.P (A i)) (b i) (v i) (x i) (y i)
  refine Eval.congr (h.tryAt (w:=w) hm (fun i => left_part (ha i)) ?_)
    ?_
  case refine_2 =>
    intro i
    unfold Twin.Grid.trial
    dsimp only [Work.charge]
    unfold attempt check
    change _ = (match ((a i).grid.check (view (m i) (Dense.words (a i).core))
      (x i) (y i)).val with
      | some k => (⟨k,4⟩ : Work Nat)
      | none => Thinner.better (RangeMode.score ((a i).common.P (A i)) (x i) (y i))
        (Dense.query (a i).core ((a i).common.P (A i)) (m i) (x i) (y i)) (w i)).val
    cases ((a i).grid.check (view (m i) (Dense.words (a i).core)) (x i) (y i)).val <;> rfl
  intro J g f hg hp
  have hh := h.short hg
  refine (h.pull hg).twin (S:=S ∘ f) (hb.pull hh) (hv.pull hh)
    (fun _ => hf _) (fun _ => hs _) (fun _ => hc _) ?_
  intro i
  have hq := Twin.Grid.check_ok (s:=(a (f i)).grid) (right_part (ha (f i)))
    (h.low _) (h.high _)
  have hh' : ((a (f i)).grid.check (view (m (f i)) (Dense.words (a (f i)).grid.a))
    (x (f i)) (y (f i))).val = none := hp i
  simp only [hh'] at hq
  exact hq

end RangeMode.AG
