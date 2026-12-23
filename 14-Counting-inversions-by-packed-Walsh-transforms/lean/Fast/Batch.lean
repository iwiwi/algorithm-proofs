module

public import Fast.Fixup

@[expose] public section
namespace Fast
open Mat

def repairCost (r t x e c : ℕ) :=
  7*c + x*(6*t*e + (6*t*r+10*t+2*t*t+5*r))

variable {F R T X : Type} [Field F] [Fintype R] [Fintype T] [Fintype X]
  {E U : Mat F X X} {P : Map F (R × X) (R × X)} {e c : ℕ}

theorem Fixup.cost (hE : Rate E e) (hU : Rate U e) (hp : Cost P c)
    (H : Mat F R T) (D : X → Mat F T R) (a : R × X → F) (z : X → F) :
    Cost (corrected E U P H D a z)
      (repairCost (Fintype.card R) (Fintype.card T) (Fintype.card X) e c) := by
  have h0 := (cost_expand (X:=X) H).comp (cost_rows hE)
  have h1 := (hp.comp h0).mix h0 (fun _ => 1) (fun y => -z y.2)
  have h2 := h1.comp (cost_cols (fun i => liftMatrix (D i) (fun b => a (b,i)) (z i)))
  have h3 (b : X → F) := ((h2.scalar (fun t => b t.2)).comp (cost_rows hU)).comp
    (cost_expand (tr H))
  have h4 := hp.mix ((hp.comp hp).comp hp) (fun _ => 3/2) (fun _ => -1/2)
  have h5 := (h3 z).mix ((h3 (fun _ => 1)).comp hp) (fun _ => 1) (fun _ => -1)
  apply (h4.mix h5 (fun _ => 1) (fun _ => 1)).more
  simp only [Fintype.card_prod,repairCost]
  exact le_of_eq (by ring)

variable [Fintype F] [DecidableEq X] {r t : ℕ}

theorem repair (h2 : (2:F) ≠ 0) (hf : Large F r)
    (hE : Rate E e) (hU : Rate U e) (hu : U ⊚ E = idm F X)
    (M : Mat F X X) (z : X → F) (hz : ∀ i, z i * z i = 1)
    (hm : E ⊚ M = diag z ⊚ E)
    (P : Map F (Fin r × X) (Fin r × X)) (a : Fin r × X → F)
    (hp : Cost P c) (he : Fixup.Diagonal E P a)
    (s : X → Finset (Fin r)) (hs : ∀ i, (s i).card ≤ t)
    (ha : ∀ b i, b ∉ s i → a (b,i) = z i) :
    Cost (rows (R:=Fin r) M) (repairCost r t (Fintype.card X) e c) := by
  choose D hd using fun i => code_left hf _ (hs i)
  have hc := Fixup.cost hE hU hp (moments F t r) D a z
  rw [Fintype.card_fin,Fintype.card_fin] at hc
  apply hc.eq
  intro x
  apply congrFun
  apply rows_inj hu
  funext u
  rw [Fixup.spectral _ _ _ _ _ _ _ h2 hu he (s:=s) hd ha hz,rows_mul,hm]
  exact (act_diag z (act E (fun i => x (u.1,i))) u.2).symm.trans
    (congrFun (act_mul (diag z) E (fun i => x (u.1,i))).symm u.2)

def batchCost (r m x g e c : ℕ) :=
  repairCost r m x e (r*((2*g+1)*(c+2*x)+2*x))

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {k d : ℕ}

/-- Prediction followed by exact repair on r copies of M. -/
theorem batch_cost (h2 : (2:F) ≠ 0) (hf : Large F r) (hr : Fintype.card J ≤ r)
    (hk : 0 < k) (hs : 2*Fintype.card J ≤ k*k) (hd : 16*r ≤ 2^d)
    (hE : Rate E e) (hU : Rate U e) (hu : U ⊚ E = idm F X)
    (M : Mat F X X) (y : X → Bits J)
    (hm : E ⊚ M = diag (fun i => chi F (∑ j, y i j)) ⊚ E)
    (f : (J → F) → Map F X X) (hc : ∀ b, Cost (f b) c)
    (he : ∀ b, Spectral E (f b) (fun i => ∑ j, b j * chi F (y i j))) :
    Cost (rows (R:=Fin r) M) (batchCost r (Fintype.card J) (Fintype.card X) (k*d) e c) := by
  obtain ⟨b,hb⟩ := shifts (lt_of_lt_of_le Fintype.card_pos hr) hk hs hd
  choose p a hcost hspec hnear using fun i =>
    predict h2 (hf.mono hr) y f hc he (k*d) (b i)
  have h := Cost.vary hcost
  rw [Fintype.card_fin] at h
  refine repair h2 hf hE hU hu M _ (fun _ => chi_sq _) hm _ (fun u => a u.1 u.2)
    h ?_ (fun i => exceptions (k*d) b (y i)) (fun i => hb (y i)) ?_
  · intro x u
    exact hspec u.1 (fun i => x (u.1,i)) u.2
  · intro j i hj
    apply hnear j i
    by_contra hn
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)

end Fast
