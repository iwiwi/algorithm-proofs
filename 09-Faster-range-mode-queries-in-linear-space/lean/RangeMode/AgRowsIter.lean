module

public import RangeMode.AgRowHistory

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

theorem rows_rate {n m t : Nat} (hn : 0<n) (hm : 0<m) (ht : n*m≤t) :
    n*m+(n+total n (fun _ => t+(n*m+n*m)))+1≤5*(n*t+1) := by
  rw [total_const,Nat.mul_add,Nat.mul_add]
  have := Nat.mul_le_mul_left n ht
  have := Nat.le_mul_of_pos_left t hn
  have := Nat.le_mul_of_pos_right n hm
  omega

variable {I : Type} {e : Env I} {n m t b z : I → Nat} {v : I → Nat → Mem}

theorem Writes.rowsHistory (he : Room e) (hn : Know e n) (hm : Know e m)
    (hw : Word e (fun i => n i*m i)) (hp : ∀ i, 0<n i) (hq : ∀ i, 0<m i)
    (ht : ∀ i, n i*m i≤t i)
    (hz : ∀ i, 2*(n i*m i)+1+(2*m i+1+b i)≤z i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      KnownRows g j (fun i => m (f i)) (fun i => v (f i)) →
      Writes g (fun i => m (f i)) (fun i => v (f i) (j i)) (fun i => t (f i)) (fun i => b (f i))) :
    Writes e (fun i => n i*m i) (fun i => Thin.pack (m i) (v i)) (fun i => n i*t i) z := by
  have len := hn.mul hm hw
  have base : Writes e (fun i => n i*m i) (fun i => Thin.pack (m i) (rowsTo (v i) 0))
      (fun i => n i*m i) z := by
    refine (Writes.constant (r:=fun _ _ => 0) len ⟨fun _ _ _ => Know.zero _⟩).congr ?_
    intro i k hk; simp [Thin.pack,rowsTo]
  refine Writes.congr (Writes.atTime (Writes.iterate
    (r:=fun i j => Thin.pack (m i) (rowsTo (v i) j)) (τ:=fun i _ => t i)
    (b:=fun i => 2*m i+1+b i) hn base hz ?_) 5
    (fun i => rows_rate (hp i) (hq i) (ht i))) ?_
  · intro J g f j hf hj hi hc
    have past := (hc.rows (he.pull hf) (hn.pull hf) (hm.pull hf)).past hj
      (fun i => Nat.le_of_lt (hi i))
    refine (run hf hj hi past).usingTable (b:=fun _ => 0) (fun i => by omega)
      (fun i => by dsimp; omega) (fun i => Nat.le_trans (Nat.le_mul_of_pos_left _ (hp _)) (ht _))
      (fun i => ht _) ?_
    intro K l u hu hrow
    refine (Writes.batch (t:=fun _ => 0) (len.pull (hf.trans hu)) ?_).mono
      (fun _ => by simpa [steps] using ht _)
    intro L r w k hw hk hl
    have hx := hu.trans hw
    have ha := hf.trans hx
    have hcol := hm.pull ha
    have a := (hc.pull hx).cell hk hl
    have c := (hrow.pull hw).cell (hk.mod hcol) (fun i => Nat.mod_lt _ (hq _))
    apply ((Integer.eqIf (hk.div hcol) (hj.pull hx) c a).signed (he.pull ha) _).congr
    intro i; simp only [Thin.pack,rowsTo_put]
  intro i k hk
  simp only [Thin.pack,rowsTo,ite_eq_left ((Nat.div_lt_iff_lt_mul (hq i)).mpr hk)]

end RangeMode.AG
