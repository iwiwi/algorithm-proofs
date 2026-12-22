module

public import RangeMode.AgIterate

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {x y z t u : I → Nat} {v : I → Nat → Nat}

/-- A family of constant-time callbacks, usable after adding arguments
or restricting the possible inputs. -/
structure Instant (e : Env I) (v : I → Nat → Nat) : Prop where
  get : ∀ {J : Type} {g : Env J} {f : J → I} {x : J → Nat}, Refines e g f →
    Know g x → Know g (fun j => v (f j) (x j))

theorem Instant.atKey (h : Instant e v) (hx : Know e x) :
    Know e (fun i => v i (x i)) := h.get (Refines.refl e) hx

theorem Instant.pull (h : Instant e v) (hf : Refines e g f) :
    Instant g (fun i => v (f i)) := ⟨fun hg hk => h.get (hf.trans hg) hk⟩

theorem Instant.access (h : Instant e v) (hx : Eval e x t) :
    Eval e (fun i => v i (x i)) t :=
  Eval.bind (s:=fun _ => 0) hx (h.get (e.next_refines x) (Know.bound _ _))

theorem Indexing.scorer {a : I → Band.Params} {A : I → List Nat} (h : Indexing e a A)
    (hx : Know e x) (hy : Know e y) : Instant e (fun i =>
      RangeMode.score ((a i).common.P (A i)) (x i) (y i)) :=
  ⟨fun hf hk => (h.pull hf).score (hx.pull hf) (hy.pull hf) hk⟩

theorem Indexing.palette {a : I → Band.Params} {A : I → List Nat} (h : Indexing e a A) :
    Instant e (fun i => (a i).common.p.key (A i)) := ⟨fun hf hk => (h.pull hf).key hk⟩

theorem Eval.thenEval (hx : Eval e x t) (hy : Eval (e.next x) y t) : Eval e y t :=
  (hx.bind hy).atTime 2 (fun _ => by omega)

theorem Eval.thenKnow (hx : Eval e x t) (hy : Know (e.next x) y) : Eval e y t :=
  Eval.bind (s:=fun _ => 0) hx hy

theorem Eval.next₂ (hx : Eval e x t) (y z : I → Nat) :
    Eval ((e.next y).next z) x t := (hx.next y).next z

theorem Eval.afterPair (hx : Eval e x t) (hy : Eval e y t)
    (h : ∀ {g : Env I}, Refines e g id → Know g x → Know g y → Know g z) :
    Eval e z t := by
  apply hx.thenEval
  apply (hy.next x).thenKnow
  exact h ((e.next_refines x).trans ((e.next x).next_refines y))
    ((Know.bound _ _).next _) (Know.bound _ _)

theorem Eval.choose (hx : Eval e x t) (hy : Eval e y t)
    (hz : Eval e z t) (hu : Eval e u t) :
    Eval e (fun i => if x i<y i then z i else u i) t := by
  apply hx.thenEval
  apply (hy.next x).thenEval
  apply Eval.casesLE (Know.bound (e.next x) y) ((Know.bound e x).next y)
  · exact ((hu.next₂ x y).cut _).congr (fun p => (ite_eq_right (Nat.not_lt.mpr p.property)).symm)
  exact ((hz.next₂ x y).cut _).congr (fun p => (ite_eq_left p.property).symm)

end RangeMode.AG
