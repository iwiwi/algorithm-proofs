module

public import Fast.CComplete

@[expose] public section
namespace Fast.Cascade
open Mat

set_option synthInstance.maxSize 512

variable {F A V X I J : Type} [Field F] [Fintype A] [DecidableEq A]
    [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {c d v : ℕ}

omit [DecidableEq X] in
theorem enough {M : Mat F X X}
    (h : Cost (rows (R:=V) M) (Fintype.card (V × X)*c))
    (hv : Fintype.card V = 2^v) (hs : v ≤ Fintype.card A) :
    Rate (idm F (Bits A) ⊠ M) c := by
  let l := Fintype.card A-v
  let Q := Fin (2^l)
  have he : Fintype.card (Q × V) = Fintype.card (Bits A) := by
    rw [Fintype.card_prod,hv,Fintype.card_fun,ZMod.card,Fintype.card_fin,← pow_add]
    exact congrArg (fun i : ℕ => (2:ℕ)^i) (Nat.sub_add_cancel hs)
  apply rate_batched _ he
  have hp := (Cost.batch (K:=Q) h).pre (Equiv.prodAssoc Q V X).symm
  apply (hp.post (Equiv.prodAssoc _ _ _)).more
  simp only [Fintype.card_prod]
  exact le_of_eq (by ring)

theorem flat_rate (h2 : (2:F) ≠ 0) (hc : Rate (axisH F I) c) :
    Rate (walsh F (J × (I ⊕ I))) (Fintype.card J*c+1) := by
  classical
  exact ((Rate.power (I:=J) hc).scalar (denom F I ^ Fintype.card J)).eq
    (flatten J I) (flat_walsh h2)

theorem whole (h2 : (2:F) ≠ 0)
    (h : Cost (rows (R:=V) (power J (axisH F I)))
      (Fintype.card (V × (J → Axis I))*c))
    (hv : Fintype.card V = 2^v) (hs : v ≤ Fintype.card A)
    (ha : Rate (walsh F A) d) :
    Rate (walsh F (A ⊕ (J × (I ⊕ I)))) (c+d+1) := by
  have hx := enough h hv hs
  have hb : Rate (walsh F A ⊠ idm F (J → Axis I)) d := by
    simpa using ha.kron (Rate.idm F (J → Axis I))
  have hc := hx.mul hb
  rw [mul_kron,mul_id,id_mul] at hc
  let e := (Equiv.sumArrowEquivProdArrow A (J × (I ⊕ I)) Bit).trans
    (Equiv.prodCongr (Equiv.refl _) (flatten J I))
  apply (hc.scalar (denom F I ^ Fintype.card J)).eq e
  intro x y
  rw [sum_walsh,kron,flat_walsh h2,mul_left_comm]
  rfl

variable [Fintype F] {n r m t a k z i : ℕ}

def layoutPrice (a r m k z t c : ℕ) :=
  coreRate m (guessRate (copies a) (k*z) (allowance a*(c+1)) (waves a (c+1))) c +
    ((r+allowance a+t)*3+(allowance a*(c+1)+1))+1

theorem one_step (h2 : (2:F) ≠ 0) (hf : Large F (2^r)) (hf' : Large F (2^a))
    (hm : m ≤ 2^a) (hm' : 0 < m) (hr : m ≤ 2^r) (hr' : m*m ≤ 2^r)
    (hk : 0 < k) (hs : 2*m ≤ k*k) (hz : 16*2^r ≤ 2^z)
    (h1 : Rate (walsh F (Fin i)) c) (h2i : Rate (walsh F (Fin (i+i))) c)
    (hn : n = r+allowance a+(m+allowance a)*(i+i)+t) :
    Rate (walsh F (Fin n)) (layoutPrice a r m k z t c) := by
  classical
  let J := Fin m
  let I := Fin i
  have hc : Rate (axisH F I) (c+1) :=
    rate_axis (walsh_rate_equiv (Fintype.equivOfCardEq (by simp [I])) h2i)
  have : Nonempty J := ⟨⟨0,hm'⟩⟩
  obtain ⟨R,W,fr,fw,T,e,he,hbound,_,hw,hrt,ct,hp⟩ :=
    supply (a:=a) (J:=J) h2 hf' hc (by simpa [J])
  have hq := complete h2 hf (by simpa [J]) (by simpa [J])
    hk (by simpa [J]) hz h1 hw hrt ct hp
  let L := Fin (r+allowance a+t)
  let D := Fin (allowance a)
  let A := L ⊕ (D × (I ⊕ I))
  have hv : Fintype.card (Fin (2^r) × R) = 2^(r+e) := by
    rw [Fintype.card_prod,Fintype.card_fin,he,pow_add]
  have hfit : r+e ≤ Fintype.card A := by
    simp only [A,L,D,I,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    rw [Nat.mul_add _ _ 1,Nat.mul_one] at hbound
    simp only [I,Fintype.card_fin] at hbound
    omega
  have ha := rate_sum (naive F L) (flat_rate (J:=D) h2 hc)
  have hu := whole h2 hq hv hfit ha
  simp only [L,D,J,Fintype.card_fin] at hu
  apply walsh_rate_equiv (Fintype.equivOfCardEq _) hu
  simp only [A,L,D,I,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hn]
  ring

end Fast.Cascade
