module

public import RangeMode.AgCosts

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Packed Probe
variable {I : Type} {e : Env I} {x y z n m t : I → Nat}
  {b : I → Bool} {v : I → Tape}

def Test (e : Env I) (b : I → Bool) (t : I → Nat) :=
  Eval e (fun i => bit (b i)) t

theorem Test.choose (h : Test e b t) (hx : Know e x) (hy : Know e y) :
    Eval e (fun i => if b i then x i else y i) t :=
  Eval.thenKnow h (Flag.choose (Know.bound _ _) (hx.next _) (hy.next _))

theorem Test.le (he : Room e) (hx : Eval e x t) (hy : Eval e y t) :
    Test e (fun i => decide (x i≤y i)) t :=
  hx.afterPair hy (fun hf ha hb => Flag.le (he.pull hf) ha hb)

theorem Test.lt (he : Room e) (hx : Eval e x t) (hy : Eval e y t) :
    Test e (fun i => decide (x i<y i)) t :=
  hx.afterPair hy (fun hf ha hb => Flag.lt (he.pull hf) ha hb)

theorem Test.eq (he : Room e) (hx : Eval e x t) (hy : Eval e y t) :
    Test e (fun i => decide (x i=y i)) t :=
  hx.afterPair hy (fun hf ha hb => Flag.eq (he.pull hf) ha hb)

theorem bisection (he : Room e) (hn : Know e n) (hw : Word e (fun i => 2^(n i+1)))
    (hx : ∀ i, x i ≤ 2^n i)
    (test : ∀ {J : Type} {g : Env J} {f : J → I} {y : J → Nat}, Refines e g f →
      Know g y → (∀ i, 0<y i) → Test g (fun i => decide (x (f i)<y i)) (fun i => t (f i))) :
    Eval e x (fun i => steps (n i+1) (t i)) := by
  let a i j := trunc (x i) (2^(n i+1-j))
  have hn' := hn.add he.one (hw.le fun _ => Nat.le_of_lt Nat.lt_two_pow_self)
  have h₀ : Know e (fun i => a i 0) := by
    apply (Know.zero _).congr
    intro i
    have ht : x i<2^(n i+1) := Nat.lt_of_le_of_lt (hx i)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    simp [a,trunc,Nat.div_eq_of_lt ht]
  have h : Eval e (fun i => a i (n i+1)) (fun i => steps (n i+1) (t i)) := by
    apply sweep (t:=t) he hn' h₀
    intro J g f j hf hj hi ha
    have hu := hw.pull hf
    have hd := ((hn.pull hf).sub hj).pow (hu.le fun i =>
      Nat.pow_le_pow_right (by decide) (by omega))
    have hv : Word g (fun i => a (f i) (j i)+2^(n (f i)-j i)) := by
      apply hu.le
      intro i
      have hl : a (f i) (j i)≤2^n (f i) :=
        Nat.le_trans (Nat.div_mul_le_self ..) (hx _)
      have ht : 2^(n (f i)-j i)≤2^n (f i) :=
        Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
      rw [Nat.pow_succ]; omega
    have hc := ha.add hd hv
    apply ((test hf hc (fun _ => Nat.add_pos_right _ (Nat.pow_pos (by decide)))).choose
      ha hc).congr
    intro i
    have hh := hi i
    dsimp only [a]
    simp only [decide_eq_true_eq]
    rw [show n (f i)+1-j i=n (f i)-j i+1 by omega,
      show n (f i)+1-(j i+1)=n (f i)-j i by omega,Nat.pow_succ',
      trunc_next _ _ (Nat.pow_pos (by decide))]
  simpa [a,trunc] using h


theorem lower_bound (he : Room e) (hn : Know e n) (hw : Word e (fun i => 2^(n i+1)))
    (hm : Know e m) (hs : ∀ i, m i≤2^n i)
    (hv : Access e m v t) (ho : ∀ i j k, j≤k → v i j≤v i k) (hx : Know e x) :
    Eval e (fun i => threshold (m i) (v i) (x i)) (fun i => steps (n i+1) (t i)) := by
  apply bisection he hn hw (fun i => Nat.le_trans (threshold_le ..) (hs i))
  intro J g f y hf hy hp
  apply Eval.casesLE hy (hm.pull hf)
  · let P := fun i => y i≤m (f i)
    have hg := he.pull hf
    have ha := (hy.sub hg.one).cut P
    have hh (i : Subtype P) : y i.val-1<m (f i.val) := by
      have := i.property; have := hp i.val; unfold P at *; omega
    have hy' := hv.get (hf.trans (g.on_refines _)) ha hh
    apply Eval.congr (Test.le (hg.cut _) (((hx.pull hf).cut P).eval _) hy')
    intro i
    apply congrArg bit
    simp only [decide_eq_decide]
    rw [← threshold_spec (ho _) (hh i)]
    have := hp i.val
    omega
  apply (((he.one.pull hf).cut _).eval _).congr
  intro i
  have he := Nat.lt_of_le_of_lt (threshold_le (m (f i.val)) (v (f i.val)) (x (f i.val))) i.property
  exact (bit_eq (decide_eq_true he)).symm

end RangeMode.AG
