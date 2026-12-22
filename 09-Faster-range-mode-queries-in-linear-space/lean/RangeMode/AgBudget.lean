module

public import RangeMode.AgLevels

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Digits Probe

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {x y z t n : I → Nat}
  {v u : I → VectorI} {b : I → Int}

theorem Word.le (h : Word e x) (k : ∀ i, y i ≤ x i) : Word e y :=
  fun i => Nat.lt_of_le_of_lt (k i) (h i)

theorem Eval.letVal (h : Eval e x t)
    (k : ∀ {g : Env I}, Refines e g id → Know g x → Eval g y t) : Eval e y t :=
  h.thenEval (k (e.next_refines _) (Know.bound _ _))

theorem Eval.add (h : Eval e x t) (k : Eval e y t) (hw : Word e (fun i => x i+y i)) :
    Eval e (fun i => x i+y i) t :=
  h.afterPair k (fun hf a b => a.add b (hw.pull hf))

theorem Eval.mul (h : Eval e x t) (k : Eval e y t) (hw : Word e (fun i => x i*y i)) :
    Eval e (fun i => x i*y i) t :=
  h.afterPair k (fun hf a b => a.mul b (hw.pull hf))

theorem Eval.div (h : Eval e x t) (k : Eval e y t) : Eval e (fun i => x i/y i) t :=
  h.afterPair k (fun _ a b => a.div b)

theorem Eval.mod (h : Eval e x t) (k : Eval e y t) : Eval e (fun i => x i%y i) t :=
  h.afterPair k (fun _ a b => a.mod b)

theorem Eval.sub (h : Eval e x t) (k : Eval e y t) : Eval e (fun i => x i-y i) t :=
  h.afterPair k (fun _ a b => a.sub b)

theorem Eval.pair (h : Eval e x t) (k : Eval e y t) (m : Eval e z t)
    (hw : Word e (fun i => pair (z i) (x i) (y i))) :
    Eval e (fun i => pair (z i) (x i) (y i)) t :=
  (h.mul m (hw.le (fun _ => Nat.le_add_right ..))).add k hw

theorem Eval.ringLet (h : Eval e x t)
    (k : ∀ {g : Env I}, Refines e g id → Know g x → RingEval g b t) : RingEval e b t :=
  h.thenEval (k (e.next_refines _) (Know.bound _ _))

theorem RingEval.splitLE (hx : Know e x) (hy : Know e y)
    (hl : RingEval (e.cut (fun i => x i ≤ y i)) (fun j => b j.val) (fun j => t j.val))
    (hr : RingEval (e.cut (fun i => y i < x i)) (fun j => b j.val) (fun j => t j.val)) :
    RingEval e b t := Eval.casesLE hx hy hl hr

abbrev Access (e : Env I) (n : I → Nat) (v : I → Tape) (t : I → Nat) :=
  Each e n v (fun i _ => t i)

abbrev Values (e : Env I) (n : I → Nat) (v : I → VectorI) (t : I → Nat) :=
  Terms e n v (fun i _ => t i)

theorem Values.pull (h : Values e n v t) (hf : Refines e g f) :
    Values g (fun j => n (f j)) (fun j => v (f j)) (fun j => t (f j)) :=
  ⟨fun hg hx hi => h.get (hf.trans hg) hx hi⟩

theorem Values.atIndex (h : Values e n v t) (hx : Eval e x t) (hl : ∀ i, x i<n i) :
    RingEval e (fun i => v i (x i)) t :=
  hx.ringLet (fun hf hk => h.get hf hk hl)

theorem Values.mono (h : Values e n v t) (ht : ∀ i, t i≤y i) : Values e n v y :=
  ⟨fun hf hk hl => (h.get hf hk hl).mono (fun _ => ht _)⟩

theorem Values.dot (h : Values e n v t) (k : Values e n u t)
    (he : Room e) (hn : Know e n) :
    RingEval e (fun i => RangeMode.dot (n i) (v i) (u i)) (fun i => n i*(t i+1)) := by
  apply (Terms.dot h k he hn).mono
  intro i; rw [total_const,Nat.mul_succ]; omega

theorem Values.shortDot (h : Values e n v t) (k : Values e n u t)
    (he : Room e) (hn : Eval e n t) {P : Nat} (hp : ∀ i, n i≤P) :
    RingEval e (fun i => RangeMode.dot (n i) (v i) (u i)) t := by
  apply hn.ringLet
  intro g hf hk
  apply (Values.dot (h.pull hf) (k.pull hf) (he.pull hf) hk).atTime (P+1)
  intro i
  have := Nat.mul_le_mul_right (t i+1) (hp i)
  rw [Nat.succ_mul]
  simp only [id_eq]
  omega

end RangeMode.AG
