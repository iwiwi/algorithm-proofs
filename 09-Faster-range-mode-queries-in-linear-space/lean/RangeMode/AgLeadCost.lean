module

public import RangeMode.AgDataset

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

def leadTime (a : Band.Params) (n : Nat) := n*a.L
def leadSpace (n : Nat) := 4*n+1

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {A : I → List Nat} {a : I → Band.Params}

theorem digit_cost {a : Band.Params} {n : Nat} (h : Fine.Linked Bulk.standard n a) :
    digitSteps n a.L+(n+(n+n))+1≤10*(leadTime a n+1) := by
  have := Nat.le_mul_of_pos_right n (show 0<a.L by rw [h.schedule.top]; omega)
  have := Nat.le_mul_of_pos_left a.L h.clock.pos
  unfold digitSteps leadTime
  rw [show a.L*(2*n+(n+n))=4*(n*a.L) from by
    rw [show 2*n+(n+n)=4*n by omega]; ac_rfl]
  omega

def positionsByCount (A : List Nat) :=
  sortedIdx A.length (lessCommon A) (A.length.log2+1)

theorem ordered_length (A : List Nat) : (positionsByCount A).length=A.length :=
  (sorted_perm _ _ _).length_eq.trans List.length_range

theorem Dataset.byCount (p : Dataset e a A) :
    Produces e (fun i => positionsByCount (A i))
      (fun i => digitSteps (A i).length (a i).L)
      (fun i => 2*(A i).length+1) := by
  have hh : Access e (fun i => (A i).length) (fun i => lessCommon (A i)) (fun _ => 0) :=
    ⟨fun hf hj hi => (p.n.pull hf).sub ((p.pull hf).count hj hi)⟩
  apply (sorted_write p.room p.n p.L hh (z:=fun i => 2*(A i).length+1)
    (fun _ => Nat.le_refl _)).congr
  intro i; unfold positionsByCount; rw [(p.link i).schedule.top]

theorem Dataset.leaders (p : Dataset e a A) :
    Produces e (fun i => AG.leaders (A i))
      (fun i => leadTime (a i) (A i).length) (fun i => leadSpace (A i).length) := by
  have hp := p.byCount
  unfold Produces at *
  apply (Writes.cache hp (b:=fun _ => 0) (u:=fun i => (positionsByCount (A i)).length)
    (z:=fun i => leadSpace (A i).length) _ _ _).atTime 10
  · intro i
    have := leaders_length (A i)
    have := digit_cost (p.link i)
    simp only [ordered_length]; omega
  · intro i; simp only [leadSpace,ordered_length]; omega
  · intro i; simp only [leadSpace,ordered_length]; omega
  intro J g f hf hc
  exact hc.list.filter (p:=fun i => isLast (A (f i)))
    (fun hg hj hi => (p.pull (hf.trans hg)).last hj (fun i => sorted_bound (hi i)))

end RangeMode.AG
