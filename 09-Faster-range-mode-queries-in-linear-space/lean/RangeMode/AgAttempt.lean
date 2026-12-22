module

public import RangeMode.AgBackup

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed Deep Fringe Ladder

def check (a : Band.Params) (m : Mem) (x y : Nat) :=
  (a.grid.check (view m (Dense.words a.core)) x y).val

def attempt (a : Band.Params) (A : List Nat) (m : Mem) (x y : Nat) (w : Work Nat) :=
  let P := a.common.P A
  (check a m x y).getD
    (Thinner.better (score P x y) (Dense.query a.core P m x y) w).val

theorem attempt_eq (a : Band.Params) (A : List Nat) (m : Mem) (x y : Nat) (w : Work Nat) :
    attempt a A m x y w = (match check a m x y with
    | none => Thinner.better (score (a.common.P A) x y)
      (Dense.query a.core (a.common.P A) m x y) w
    | some k => (⟨k,4⟩ : Work Nat)).val := by
  unfold attempt; cases check a m x y <;> rfl

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {l x y : I → Nat} {m : I → Mem} {w : I → Work Nat}

theorem QueryRange.tryAt (h : QueryRange e a A l x y) (hm : Reader (e.showing l) m)
    (ha : ∀ i, Agrees (Dense.words (a i).core) (m i)
      (Dense.image (a i).core ((a i).common.P (A i))))
    (hw : ∀ {J : Type} {g : Env J} {f : J → I}, Refines e g f →
      (∀ i, check (a (f i)) (m (f i)) (x (f i)) (y (f i))=none) →
      Eval g (fun i => (w (f i)).val) (fun i => (a (f i)).B)) :
    Eval e (fun i => attempt (a i) (A i) (m i) (x i) (y i) (w i))
      (fun i => (a i).B) := by
  apply h.guide.bodyTime.pin l
  intro g hg hb
  have hs := h.short hg
  have he := h.scalars.pull hs
  have hc := he.check (h.left.pull hs) (h.right.pull hs)
    ((hm.pull hs).move (he.denseWords hb))
  apply (hc.pull (h.pull hg).spare.freeze).choose (x:=fun i =>
    (Thinner.better (RangeMode.score ((a i).common.P (A i)) (x i) (y i))
      (Dense.query (a i).core ((a i).common.P (A i)) (m i) (x i) (y i)) (w i)).val)
  intro J G F hF hp
  have hf := hg.trans hF
  have hh := h.pull hf
  exact better (h.score.pull (h.short hf) |>.pull hh.spare.freeze)
    (hh.dense (hm.pull (h.short hf)) (fun _ => ha _)) (hw hf hp)

theorem QueryRange.filter {v : I → Mem} {S : I → Deep.Mask}
    (h : QueryRange e a A l x y) (hm : Reader (e.showing l) m)
    (hv : Reader (e.showing l) v)
    (ha : ∀ i, Agrees (a i).screen.words (m i)
      ((a i).screen.write ((a i).common.P (A i))))
    (hs : ∀ i, (a i).screen.Small (S i))
    (hb : ∀ i, Agrees (a i).screen.listSize (v i) ((a i).screen.codes (S i)))
    (hu : ∀ i, (a i).core.escape ((a i).common.P (A i))
      ((a i).core.b.anchor (x i)) ((a i).core.b.anchor (y i)) ≤ (a i).B) :
    Eval e (fun i => ((a i).screen.query ((a i).common.P (A i))
      (m i) (v i) (x i) (y i)).val) (fun i => (a i).B) := by
  have ht i := (Sweep.Screen.query_ok (s:=(a i).screen) (h.mono i)
    (h.low i) (h.high i) (hu i) (hs i) (ha i) (hb i)).1
  have hc := h.scalars.filter h.indexed hm hv h.left h.right h.spare h.pos h.low h.high
    ha hs hb (fun i => Nat.le_trans (ht i)
      (Nat.mul_le_mul_right _ (by decide : 1700000≤682000000000)))
  apply hc.atTime 1700000
  intro i
  exact Nat.le_trans (Nat.succ_le_succ (ht i)) (by rw [Nat.mul_succ]; exact Nat.add_le_add_left (by decide : 1≤1700000) _)

end RangeMode.AG
