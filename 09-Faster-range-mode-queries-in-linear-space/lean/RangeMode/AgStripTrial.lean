module

public import RangeMode.AgStripRun

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed Deep Fringe Ladder Sweep

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : (i : I) → Band.Strip (a i).common} {l x y : I → Nat} {m b : I → Mem}

theorem QueryRange.stripTrial (h : QueryRange e a A l x y)
    (hc : CatalogStats (e.showing l) (fun i => (z i).cat))
    (hm : Reader (e.showing l) m) (hb : Reader (e.showing l) b)
    (ha : ∀ i, Agrees ((z i).grid.size ((a i).common.P (A i))) (m i)
      ((z i).grid.writeEngine ((a i).common.P (A i))))
    (hf : ∀ i, Agrees (z i).fixed (b i) ((z i).filters ((a i).common.P (A i))))
    (left : Bool) :
    Eval e (fun i => ((z i).trial ((a i).common.P (A i)) (m i)
      (b i) left (x i) (y i)).val) (fun i => (a i).B) := by
  let w i := (z i).evaluate ((a i).common.P (A i)) (b i) left (x i) (y i)
  refine Eval.congr (h.tryAt (w:=w) hm (fun i => left_part (ha i)) ?_) ?_
  case refine_2 =>
    intro i
    unfold Band.Strip.trial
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
  refine (h.pull hg).stripe (z:=fun i => z (f i)) (hc.pull hh) (hb.pull hh)
    (fun _ => hf _) ?_ left
  intro i
  have hq := Twin.Grid.check_ok (s:=(z (f i)).grid) (right_part (ha (f i)))
    (h.low _) (h.high _)
  have hh' : ((z (f i)).grid.check (view (m (f i)) (Dense.words (z (f i)).grid.a))
    (x (f i)) (y (f i))).val = none := hp i
  simp only [hh'] at hq
  exact hq

theorem QueryRange.stripVote (h : QueryRange e a A l x y)
    (hc : CatalogStats (e.showing l) (fun i => (z i).cat))
    (hm : Reader (e.showing l) m)
    (ha : ∀ i, Agrees ((z i).size (A i)) (m i) ((z i).write (A i))) (left : Bool) :
    BestEval e (fun i => ((z i).vote ((a i).common.P (A i))
      ((a i).common.p.key (A i)) (m i) left (x i) (y i)).val)
      (fun i => (a i).B) := by
  have hs := h.scalars
  have he := hs.room
  have hn : Addr (e.showing l) (fun i => (a i).common.menuSize) :=
    hs.G.capProduct hs.B he
  have hf : Addr (e.showing l) (fun i => (z i).fixed) :=
    hs.screenWords.add ((stripSpace hc).add (hs.patchSize.add hs.patchSize he) he) he
  have ht := h.stripTrial hc (hm.move (hn.add hf he)) (hm.move hn)
    (fun i => right_part (ha i)) (fun i => right_part (left_part (ha i))) left
  exact h.vote (u:=fun i => (z i).read ((a i).common.P (A i)) (m i) left
    (x i) (y i)) hm (h.boundID ht)

end RangeMode.AG
