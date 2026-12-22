module

public import RangeMode.AgBisection

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed Deep

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {n m b x y t s : I → Nat} {v : I → Tape}

theorem Access.pull (p : Access e n v t) (hf : Refines e g f) :
    Access g (fun i => n (f i)) (fun i => v (f i)) (fun i => t (f i)) :=
  ⟨fun hg hj hi => p.get (hf.trans hg) hj hi⟩

theorem Access.mono (p : Access e n v t) (ht : ∀ i, t i≤s i) :
    Access e n v s :=
  ⟨fun hf hj hi => (p.get hf hj hi).mono (fun _ => ht _)⟩

theorem Access.index (p : Access e n v t) (hx : Eval e x t) (hl : ∀ i, x i<n i) :
    Eval e (fun i => v i (x i)) t :=
  hx.thenEval (p.get (e.next_refines x) (Know.bound _ _) hl)

theorem Access.sum (p : Access e n v t) (he : Room e) (hn : Know e n)
    (hw : Word e (fun i => total (n i) (v i))) :
    Eval e (fun i => total (n i) (v i)) (fun i => steps (n i) (t i)) := by
  apply sweep (a:=fun i j => total j (v i)) he hn (Know.zero _)
  intro J g f j hf hj hi ha
  exact (ha.eval _).add (p.get hf hj hi)
    ((hw.pull hf).le (fun i => partial_total (hi i) _))

def packedTail (b n : Nat) (v : Tape) (j : Nat) :=
  Packed.encode b j (fun i => v (n-j+i))

theorem tail_step (b n : Nat) (v : Tape) {j : Nat} (hj : j<n) :
    packedTail b n v (j+1)=b*packedTail b n v j+v (n-(j+1)) := by
  unfold packedTail
  rw [Packed.encode,Nat.add_zero]
  have he : (fun i => v (n-(j+1)+(i+1)))=(fun i => v (n-j+i)) :=
    funext (fun i => by rw [show n-(j+1)+(i+1)=n-j+i by omega])
  rw [he,Nat.add_zero]

theorem tail_bound {b n j : Nat} {v : Tape} (hv : ∀ i<n, v i<b) (hj : j≤n) :
    packedTail b n v j < b^n := by
  by_cases hp : 0<b
  · exact Nat.lt_of_lt_of_le (encode_lt (fun i hi => hv (n-j+i) (by omega)))
      (Nat.pow_le_pow_right hp hj)
  have hn : n=0 := by
    by_cases h : n=0
    · exact h
    have := hv 0 (by omega); omega
  rw [hn,show j=0 by omega,Nat.pow_zero]
  exact Nat.zero_lt_one

theorem Access.pack (p : Access e n v t) (he : Room e) (hn : Know e n) (hb : Know e b)
    (hv : ∀ i j, j<n i → v i j<b i) (hw : Word e (fun i => b i^n i)) :
    Eval e (fun i => Packed.encode (b i) (n i) (v i)) (fun i => steps (n i) (t i)) := by
  let a := fun i => packedTail (b i) (n i) (v i)
  have h : Eval e (fun i => a i (n i)) (fun i => steps (n i) (t i)) := by
    apply sweep he hn (Know.zero _)
    intro J g f j hf hj hi ha
    have hx := (hn.pull hf).sub hj |>.sub (he.pull hf).one
    have hy := p.get hf hx (fun i => by have := hi i; omega)
    have hu (i) : a (f i) (j i+1)<2^(g.a i).w :=
      Nat.lt_trans (tail_bound (hv _) (hi i)) (hw.pull hf i)
    have hm : Word g (fun i => b (f i)*a (f i) (j i)) := by
      intro i
      have hk := hu i
      unfold a at hk; rw [tail_step _ _ _ (hi i)] at hk
      exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) hk
    apply ((((hb.pull hf).mul ha hm).eval _).add hy _).congr
    · intro i; simp only [a,tail_step _ _ _ (hi i),Nat.sub_sub]
    intro i; simpa only [a,tail_step _ _ _ (hi i),Nat.sub_sub] using hu i
  exact h.congr (fun _ => by simp [a,packedTail])

end RangeMode.AG
