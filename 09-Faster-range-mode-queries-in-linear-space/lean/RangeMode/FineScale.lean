module

public import RangeMode.FineRun
public import RangeMode.BandResult

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

open Cross.Wide (factorW cutoffW)
variable {c : Bulk.Core} {n : Nat}

def plan (c : Bulk.Core) (L : Nat) (h : cutoffW c 1≤L) :=
  Band.construct c (by decide : 0<1) h (Nat.pow_pos (by decide) : 0<2^L)
    (by rw [Nat.log2_two_pow,Nat.one_mul]; exact Nat.le_refl _)

structure Linked (c : Bulk.Core) (n : Nat) (a : Band.Params) : Prop where
  schedule : Band.Choice c 1 (n.log2+1) (2^(n.log2+1)) a
  clock : Clock n a.B a.Q (n.log2+1) (factorW c 1)
  rank : 2^(Linear.grid (n.log2+1)) ≤ a.Q
  space : a.W≤4*n
  limit : a.V≤2*a.B
  pace : a.B^2*(n.log2+1)^4 ≤ Band.coeff c 1*n*((n.log2+1).log2+1)

theorem link (hn : 0<n) (h : cutoffW c 1≤n.log2+1) :
    Linked c n (plan c _ h).val := by
  let L := n.log2+1
  let a := (plan c L h).val
  obtain ⟨hz,he,hr,hv,hf,hs⟩ := (plan c L h).property
  change Band.Choice c 1 L (2^L) a at hz
  change a.b=min (2^L).log2 (Band.exponent (factorW c 1) L) at he
  change a.r=(L/factorW c 1).log2 at hr
  change a.v=a.r-(a.r.log2+1) at hv
  change factorW c 1*a.t≤L at hf
  change L≤a.t*a.t at hs
  obtain ⟨lo,hi⟩ := Deep.cutoff n hn
  have eq : a.Q*a.B=2^L := by rw [a.QB,Band.Params.N,hz.top]
  have hw := Band.linear hz hi
  have ht := hz.top
  unfold Band.Params.L at ht
  have ho := a.ord
  have h₁ : a.b=Band.exponent (factorW c 1) L := by
    rw [he,Nat.log2_two_pow,Nat.min_eq_right (by dsimp only [Band.exponent]; omega)]
  have h₂ : a.q≤a.b+a.r+(a.v+2*a.r)+1 := by
    dsimp only [Band.exponent] at h₁; rw [←hr,←hv] at h₁; omega
  have h₃ : a.V≤2*a.B := by
    unfold Band.Params.V Band.Params.B; rw [←Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : L≤2*n := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hi
  have hp : 0<factorW c 1 := Nat.mul_pos (Nat.mul_pos (by decide) c.unit_pos) (by decide)
  have h₄ : n≤a.W := Nat.le_trans (Nat.le_of_lt lo) (by change 2^L≤a.W; rw [←hz.top]; exact a.NW)
  refine ⟨hz,⟨⟨hn,a.bp,by rwa [eq],by rwa [eq]⟩,eq,hl,
    Nat.le_trans (Nat.le_mul_of_pos_right _ a.tp) hf,hp,
    by rw [←hr]; have := a.big; omega,?_,?_⟩,?_,hw,h₃,?_⟩
  · change a.B=2^(Band.exponent (factorW c 1) L)
    rw [Band.Params.B,h₁]
  · dsimp only; rw [←hr,←hv]; omega
  · have he' : L.log2≤a.r+a.r := by
      have hu := Nat.le_trans (Nat.log2_self_le (show L≠0 by unfold L; omega)) hs
      rw [a.eq,←Nat.pow_add] at hu
      exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hu
    change 2^(Linear.grid L)≤2^a.q
    exact Nat.pow_le_pow_right (by decide) (by unfold Linear.grid; omega)
  apply Nat.le_of_mul_le_mul_left _ hn
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₄)
  rw [← Nat.mul_assoc a.W]
  apply Nat.le_trans (Band.scaling hz hi)
  rw [Nat.pow_two]; exact Nat.le_of_eq (by ac_rfl)

end RangeMode.Fine
