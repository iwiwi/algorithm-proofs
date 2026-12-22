module

public import RangeMode.AgSaturated

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Fringe

theorem Timing.pairQuery {I : Type} {e : Env I} {a : I → Band.Params}
    {A : I → List Nat} {l : I → Nat} {v : I → Best}
    (h : Timing (e.showing l) a) (hd : Scratch e l (fun i => querySpace (a i)))
    (hl : ∀ i, 0<l i) (hi : Indexing (e.showing l) a A)
    (k : ∀ {g : Env I}, Refines e g id → QueryContext g a A l →
      BestEval g v (fun i => (a i).B)) :
    BestEval e v (fun i => (a i).B) :=
  ⟨h.query hd hl hi (fun hf hc => (k hf hc).key),
    h.query hd hl hi (fun hf hc => (k hf hc).freq)⟩

namespace CallState

variable {c : Bulk.Core}

theorem optimal (s : CallState c) :
    Opt s.A (Fine.left s.a.B s.l s.z) (Fine.right s.a.B s.l s.z) s.result :=
  (Fine.answer_ok (v:=⟨0,s.r,s.m⟩) (m:=s.m) s.scale s.high s.report
    ⟨fun _ => rfl,rfl⟩).1

theorem answer (c : Bulk.Core) :
    BestEval (env c) result (fun i => i.a.B) := by
  have he := (timing c).toScalars
  have hz : Know (env c) (fun s => s.r (user 13)) :=
    Know.reg _ (user 13) (show user 13<32 by decide)
  have ht := (he.room.two.mul he.B he.BN).pull (scratch c).freeze
  apply BestEval.casesLE ht hz
  · have hf := (env c).on_refines (Subtype.val : {s : CallState c // s.saturated} → _)
    have hd := (scratch c).pull hf
    have hs := (scratch c).short hf
    apply ((timing c).pull hs).pairQuery hd (fun i => i.val.positive) ((indexing c).pull hs)
    intro g hg hc
    have hh := hs.trans (hd.short hg)
    have hr : QueryRange g (fun i => i.val.a) (fun i => i.val.A) (fun i => i.val.line)
        (fun i => i.val.first) (fun i => i.val.last) :=
      ⟨hc,(firstKnown c).pull hh,(lastKnown c).pull hh,
        fun i => i.val.first_le i.property,fun i => i.val.last_lt⟩
    exact (hr.call ((length c).pull hh)).congr (fun i => (i.val.sat_result i.property).symm)
  have hx : Know (env c) (fun s => s.r (user 12)) :=
    Know.reg _ (user 12) (show user 12<32 by decide)
  exact ⟨((hx.cut _).eval _).congr (fun i => congrArg Best.key (i.val.low_result i.property).symm),
    ((hz.cut _).eval _).congr (fun i => congrArg Best.freq (i.val.low_result i.property).symm)⟩

end CallState

end RangeMode.AG
