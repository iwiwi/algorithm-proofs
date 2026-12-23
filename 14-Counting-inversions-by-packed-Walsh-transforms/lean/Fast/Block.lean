module

public import Fast.Layout
public import Mathlib.Tactic.GCongr

@[expose] public section
namespace Fast
open Mat Letters
set_option synthInstance.maxSize 768

/-- First cost every iteration, including the operators that read a batch
of compressed spectra. Variables t and p count classes and auxiliary axes. -/
def localCost (r m v w t p g c : ℕ) :=
  batchCost r m v g ((m+p)*(c+2)) (routeCost v w m (p+1) t (c+1))

theorem local_factor (r m v w t p g c x : ℕ) :
    batchCost r m (v*x) g ((m+p)*(c+2)) (x*routeCost v w m (p+1) t (c+1)) =
    x * localCost r m v w t p g c := by
  unfold localCost batchCost repairCost
  ring

variable {F : Type} [Field F] [Fintype F]
  {r m v w t p k d c u l q j i a n : ℕ}

theorem route_rate {V W C J D I A : Type}
    [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype W] [Fintype C]
    (h2 : (2:F) ≠ 0) (hf : Large F r)
    (rt : Routing F V W C D)
    (hm : Fintype.card J%2=1) (hr : Fintype.card J ≤ r) (hk : 0 < k)
    (hs : 2*Fintype.card J ≤ k*k) (hd : 16*r ≤ 2^d)
    (hv : r * Fintype.card V = 2^Fintype.card A)
    (h1 : Rate (walsh F I) c) (h2i : Rate (walsh F (I ⊕ I)) c)
    (hb : localCost r (Fintype.card J) (Fintype.card V) (Fintype.card W)
      (Fintype.card C) (Fintype.card D) (k*d) c ≤ r*Fintype.card V*u) :
    Rate (walsh F (A ⊕ Address J D I)) (u + Fintype.card A*3 + 1) := by
  have hE := stack_rate (V:=V) (J:=J) (D:=D)
    ((forward_rate h1).more (show c+1 ≤ c+2 by omega))
  have hU := stack_rate (V:=V) (J:=J) (D:=D) (inverse_rate h1)
  have h := batch_cost h2 hf hr hk hs hd hE hU (stack_back h2)
    (stack V J D (axisH F I)) signs (spectral_total h2 hm)
    (batchStage V) (rt.stages (rate_axis h2i)) (fun b => spectral_stage h2 b)
  apply layout (V:=V) h2 _ hv
  rw [Fintype.card_prod,Fintype.card_option,local_factor] at h
  apply h.more
  exact (Nat.mul_le_mul_left _ hb).trans (le_of_eq (by ring))

theorem one_block (h2 : (2:F) ≠ 0) (hf : Large F r)
    (hl : l%2=1) (hfl : Large F l) (hj : q^l * q^l < 2^j)
    (hm : m%2=1) (hr : m ≤ r) (hk : 0 < k) (hs : 2*m ≤ k*k) (hd : 16*r ≤ 2^d)
    (hv : r * q^l = 2^a)
    (h1 : Rate (walsh F (Fin i)) c) (h2i : Rate (walsh F (Fin (i+i))) c)
    (hb : localCost r m (q^l) ((l*q+1)^(l/2)) (2^l*((2^(2*l)+1)*j)) (l*q) (k*d) c
      ≤ r*q^l*u)
    (hn : n = a+(m+l*q)*(i+i)+t) :
    Rate (walsh F (Fin n)) (u+a*3+1+t*3) := by
  obtain ⟨rt⟩ := route hl hfl hj
  obtain ⟨ev,ew,ec,ep⟩ := sizes l q j
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have h := route_rate (J:=Fin m) (A:=Fin a) (u:=u) h2 hf rt
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) hk (by rwa [Fintype.card_fin]) hd
    (by rwa [Fintype.card_fin,ev]) h1
    (walsh_rate_equiv (Fintype.equivOfCardEq (by simp)) h2i)
    (by rwa [Fintype.card_fin,ev,ew,ec,ep])
  have e := rate_sum h (naive F (Fin t))
  rw [Fintype.card_fin,Fintype.card_fin] at e
  apply walsh_rate_equiv (Fintype.equivOfCardEq _) e
  simp only [Address,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ep,hn,Nat.add_mul]

end Fast
