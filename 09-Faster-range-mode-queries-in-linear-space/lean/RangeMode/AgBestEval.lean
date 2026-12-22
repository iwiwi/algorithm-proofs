module

public import RangeMode.AgTrial

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed Deep Fringe Ladder Sweep

structure BestEval {I : Type} (e : Env I) (v : I → Best) (t : I → Nat) : Prop where
  key : Eval e (fun i => (v i).key) t
  freq : Eval e (fun i => (v i).freq) t

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {t z l : I → Nat} {v : I → Best} {b c : I → Work Best}

theorem BestEval.pull (h : BestEval e v t) (hf : Refines e g f) :
    BestEval g (fun i => v (f i)) (fun i => t (f i)) :=
  ⟨h.key.pull hf,h.freq.pull hf⟩

theorem BestEval.congr {u : I → Best} (h : BestEval e v t) (hv : ∀ i, v i=u i) :
    BestEval e u t := funext hv ▸ h

theorem BestEval.better (h : BestEval e (fun i => (b i).val) t)
    (k : BestEval e (fun i => (c i).val) t) :
    BestEval e (fun i => (RangeMode.Span.better (b i) (c i)).val) t := by
  constructor
  · apply (k.freq.choose h.freq h.key k.key).congr
    intro i
    simp only [RangeMode.Span.better]
    split <;> split <;> first | rfl | omega
  · apply (k.freq.choose h.freq h.freq k.freq).congr
    intro i
    simp only [RangeMode.Span.better]
    split <;> split <;> first | rfl | omega

theorem BestEval.pin (hz : Eval e z t) (l : I → Nat)
    (k : ∀ {g : Env I}, Refines e g id → Know (g.showing l) z → BestEval g v t) :
    BestEval e v t :=
  ⟨hz.pin l fun hf hk => (k hf hk).key, hz.pin l fun hf hk => (k hf hk).freq⟩

variable {a : I → Band.Params} {A : I → List Nat} {x y : I → Nat}
  {m d : I → Mem} {u : I → Work Nat}

theorem QueryRange.vote (h : QueryRange e a A l x y) (hm : Reader (e.showing l) m)
    (hu : Eval e (fun i => (u i).val) (fun i => (a i).B)) :
    BestEval e (fun i =>
      let v := (a i).common.p.run ((a i).common.P (A i)) (m i) (x i) (y i) (u i)
      ⟨(a i).common.p.key (A i) v.val,RangeMode.score ((a i).common.P (A i)) (x i) (y i) v.val⟩)
      (fun i => (a i).B) := by
  have hf := h.spare.freeze
  have hi := h.indexed.pull hf
  have hc := h.scalars.pull hf
  have hv := hi.rapid hc.B hc.M (h.left.pull hf) (h.right.pull hf) (hm.pull hf) hu
  exact ⟨hi.palette.access hv,(h.score.pull hf).access hv⟩

theorem QueryRange.boundID (h : QueryRange e a A l x y)
    (hu : Eval e (fun i => (u i).val) (fun i => (a i).B)) :
    Eval e (fun i => if (u i).val < (a i).common.Q then (u i).val else 0)
      (fun i => (a i).B) := by
  have hq := h.scalars.Q.congr (fun i => (a i).eq_q.symm)
  exact hu.choose ((hq.pull h.spare.freeze).eval _) hu ((Know.zero _).eval _)

theorem QueryRange.common {S : I → Deep.Mask} (h : QueryRange e a A l x y)
    (hm : Reader (e.showing l) m) (hd : Reader (e.showing l) d)
    (ha : ∀ i, Agrees ((a i).common.words (A i)) (m i) ((a i).common.write (A i)))
    (hs : ∀ i, (a i).screen.Small (S i))
    (hc : ∀ i, Agrees (a i).screen.listSize (d i) ((a i).screen.codes (S i))) :
    BestEval e (fun i => ((a i).common.vote ((a i).common.P (A i))
      ((a i).common.p.key (A i)) (m i) (d i) (x i) (y i)).val)
      (fun i => (a i).B) := by
  have hs' := h.scalars
  have hn : Addr (e.showing l) (fun i => (a i).common.menuSize) :=
    hs'.G.capProduct hs'.B hs'.room
  have ht := h.trial (S:=S) (hm.move (hn.add h.fixed hs'.room)) (hm.move hn) hd
    (fun i => right_part (ha i)) (fun i => right_part (left_part (ha i))) hs hc
  exact h.vote (u:=fun i => (a i).common.choose ((a i).common.P (A i))
    (m i) (d i) (x i) (y i)) hm (h.boundID ht)

end RangeMode.AG
