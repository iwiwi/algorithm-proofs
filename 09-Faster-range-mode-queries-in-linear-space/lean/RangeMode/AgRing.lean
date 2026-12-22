module

public import RangeMode.AgMod

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

theorem Goes.constant (a : Arena) (r m : Tape) (i x : Nat) :
    Goes a (Block.lit i x) r m (put r i (x%2^a.w)) m 1 := by
  intro pc p hs _
  have ht : Trace a p ⟨pc,r,m⟩ (exec a.w ⟨pc,r,m⟩ (.const i x)) 1 :=
    .step hs.one trivial (EqTo.refl _ _)
  exact ⟨1,Nat.le_refl _,ht⟩

variable {I : Type} {e : Env I} {x y : I → Int} {t : I → Nat}

theorem RingKnow.litNat (e : Env I) (n : Nat) : RingKnow e (fun _ => (n : Int)) := by
  intro k ρ _
  refine ⟨Block.lit k n,1,?_⟩
  intro i r m _ _
  exact ⟨_,Goes.constant _ r m k n,EqTo.after (Nat.le_refl _) _ _,by simp [put,residue_nat]⟩

theorem RingKnow.lit (e : Env I) (n : Int) : RingKnow e (fun _ => n) :=
  ((litNat e n.toNat).sub (litNat e (-n).toNat)).congr (fun _ => by omega)

theorem RingKnow.zero (e : Env I) : RingKnow e (fun _ => 0) := lit e 0

theorem RingEval.add (h : RingEval e x t) (k : RingEval e y t) :
    RingEval e (fun i => x i+y i) t := by
  apply Eval.afterPair h k
  intro g hf hx hy
  apply hx.op hy .add
  intro i _ _
  rw [hf.same]; exact residue_add ..

theorem RingEval.mul (h : RingEval e x t) (k : RingEval e y t) :
    RingEval e (fun i => x i*y i) t := by
  apply Eval.afterPair h k
  intro g hf hx hy
  apply hx.op hy .mul
  intro i _ _
  rw [hf.same]; exact residue_mul ..

theorem RingEval.sub (h : RingEval e x t) (k : RingEval e y t) :
    RingEval e (fun i => x i-y i) t := by
  apply Eval.afterPair h k
  intro g hf hx hy
  apply hx.op hy .sub
  intro i _ _
  rw [hf.same]; exact residue_sub ..

theorem RingKnow.eval (h : RingKnow e x) (t : I → Nat) : RingEval e x t := Know.eval h t

theorem RingEval.mono (h : RingEval e x t) {s : I → Nat} (ht : ∀ i, t i≤s i) :
    RingEval e x s := Eval.mono h ht

theorem RingEval.atTime (h : RingEval e x t) {s : I → Nat} (D : Nat)
    (ht : ∀ i, t i+1≤D*(s i+1)) : RingEval e x s := Eval.atTime h D ht

theorem RingEval.natural (h : RingEval e x t) (hp : ∀ i, 0≤x i)
    (hu : ∀ i, (x i).natAbs<2^(e.a i).w) :
    Eval e (fun i => (x i).toNat) t :=
  Eval.congr h (fun i => residue_small (hp i) (by have := hu i; omega))

structure Terms (e : Env I) (n : I → Nat) (v : I → VectorI) (τ : I → Nat → Nat) : Prop where
  get : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat}, Refines e g f →
    Know g j → (∀ i, j i<n (f i)) →
    RingEval g (fun i => v (f i) (j i)) (fun i => τ (f i) (j i))

variable {n : I → Nat} {v u : I → VectorI} {τ : I → Nat → Nat}

theorem Terms.sum (h : Terms e n v τ) (he : Room e) (hn : Know e n) :
    RingEval e (fun i => sumI (n i) (v i)) (fun i => n i+total (n i) (τ i)) := by
  let d := fun i j (_ : Nat) => residue (e.a i).w (sumI j (v i))
  let g := e.iter n 1 d
  have hi : ∀ j<1, Know e (fun i => d i 0 j) := fun _ _ => RingKnow.zero e
  have hg : Tuple g 1 (fun p => d p.i (p.j+1)) (fun p => τ p.i p.j) := by
    intro j hj
    have hk : RingKnow g (fun p => sumI p.j (v p.i)) := Know.acc e n 1 d hj
    have ht := h.get (e.iter_refines n 1 d) (Know.index e n 1 d) (fun p => p.lt)
    exact (hk.eval _).add ht
  exact iterate0 (τ:=τ) (v:=d) he hn hi hg 0 Nat.zero_lt_one

theorem Terms.dot (h : Terms e n v τ) (k : Terms e n u τ) (he : Room e) (hn : Know e n) :
    RingEval e (fun i => RangeMode.dot (n i) (v i) (u i)) (fun i => n i+total (n i) (τ i)) := by
  have a : Terms e n (fun i j => v i j*u i j) τ :=
    ⟨fun hf hx hi => (h.get hf hx hi).mul (k.get hf hx hi)⟩
  exact a.sum he hn

end RangeMode.AG
