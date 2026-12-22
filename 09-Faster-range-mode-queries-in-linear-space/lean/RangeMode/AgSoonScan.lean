module

public import RangeMode.AgEarliestPath

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Positions (key ord)

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {j f : I → Nat}

theorem Dataset.finishAt (p : Dataset e a A) (hf : Know e f)
    (hpos : ∀ i, 0<f i) (hc : ∀ i, f i≤(a i).N)
    (hj : Know e j) (hi : ∀ i, j i<(A i).length) :
    Know e (fun i => AG.finishAt (A i) (f i) (j i)) := by
  have ht := (p.ordinal hj hi).add hf (p.broad (fun i => by
    have := Positions.ord_lt (hi i)
    have := List.count_le_length (a:=Positions.key (A i) (j i)) (l:=A i)
    have := hc i; have := link_small (p.link i); omega))
  apply Know.casesLE ht (p.count hj hi)
  · have hh := p.pull (e.on_refines (Subtype.val (p:=fun i =>
      ord (A i) (j i)+f i≤(A i).count (Positions.key (A i) (j i)))))
    apply (hh.reach (hj.cut _) (fun _ => hi _) (ht.cut _)
      (fun i => by have := hpos i.val; omega) (fun i => i.property)).congr
    intro i; rw [AG.finishAt,ite_eq_left i.property]
  apply ((p.n.add p.room.one (p.nat (fun i => link_small (p.link i)))).cut _).congr
  intro i; rw [AG.finishAt,ite_eq_right (Nat.not_le_of_lt i.property)]

def roundTime (a : Band.Params) := a.N*(a.L+1)

theorem Dataset.soon (p : Dataset e a A) (hf : Know e f)
    (hpos : ∀ i, 0<f i) (hc : ∀ i, f i≤(a i).N) :
    Writes e (fun i => (A i).length)
      (fun i j => (AG.soon (A i) (f i) (a i).L j : Int))
      (fun i => roundTime (a i)) (fun i => 2*(A i).length+1) := by
  have hu : Access e (fun i => (A i).length)
      (fun i => AG.soon (A i) (f i) 0) (fun _ => 0) :=
    ⟨fun hh hj hi => (p.pull hh).finishAt (hf.pull hh) (fun _ => hpos _)
      (fun _ => hc _) hj hi⟩
  apply (Writes.scan (v:=fun i => AG.soon (A i) (f i)) p.n p.L hu _).atTime 2
  · intro i
    simp only [rounds,steps,roundTime,Nat.add_zero,Nat.mul_add,Nat.mul_one]
    have hh := link_small (p.link i)
    have := Nat.mul_le_mul_right (a i).L hh
    rw [Nat.succ_mul] at this
    omega
  intro J g h d k hh hd hi ht hk hl
  have pp := p.pull hh
  have hpow := pp.pow hd (fun i => by have := hi i; omega)
  have hu' := hk.add hpow (pp.broad (fun i => by
    have h1 := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt (hi i))
    change 2^d i≤(a (h i)).N at h1
    have := hl i; have := link_small (pp.link i); omega))
  simp only [AG.soon]
  apply (ht.at hk hl).min
  apply Know.casesLE pp.n hu'
  · apply ((pp.n.add pp.room.one (pp.nat (fun i => link_small (pp.link i)))).cut _).congr
    intro i; rw [ite_eq_right (Nat.not_lt_of_le i.property)]
  apply ((ht.pull (g.on_refines _)).at (hu'.cut _) (fun i => i.property)).congr
  intro i; rw [ite_eq_left i.property]

end RangeMode.AG
