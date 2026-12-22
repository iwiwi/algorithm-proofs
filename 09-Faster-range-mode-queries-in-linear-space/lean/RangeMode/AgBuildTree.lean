module

public import RangeMode.AgRecoverWord

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Bulk Probe

theorem thin_product (a : Band.Params) : thinWork a≤productWork a :=
  Nat.le_mul_of_pos_right _ a.dp

theorem product_positive (a : Band.Params) : 0<productWork a :=
  Nat.lt_of_lt_of_le (thin_positive a) (thin_product a)

theorem table_charge (a : Band.Params) : a.H.table≤productWork a :=
  Nat.le_trans (thin_table _) (thin_product _)

theorem table_space (a : Band.Params) : a.H.table≤a.W :=
  Nat.le_trans (thin_table _) (thin_W _)

theorem accum_cost (a : Band.Params) :
    a.H.table+(a.d+total a.d (fun _ => thinWork a+(a.H.table+a.H.table)))+1≤
      5*(productWork a+1) := by
  have ht := table_charge a
  have hv := Nat.mul_le_mul_left a.d (thin_table a)
  have hd : a.d≤productWork a := Nat.le_mul_of_pos_left _ (thin_positive _)
  rw [total_const,Nat.mul_add,Nat.mul_add,Nat.mul_comm a.d (thinWork a)]
  rw [Nat.mul_comm a.d (thinWork a)] at hv
  unfold productWork at *; omega

variable {I : Type} {e : Env I} {a : I → Band.Params} {X Y : I → Matrix}

theorem PreparedTree.accum (h : PreparedTree e a)
    (hx : Entries e (fun i => (a i).Q) (fun i => (a i).d) X)
    (hy : Entries e (fun i => (a i).Q) (fun i => (a i).d) Y) :
    Writes e (fun i => (a i).H.table) (fun i => dotTape (a i) (X i) (Y i) (a i).d)
      (fun i => productWork (a i)) (fun i => 9*(a i).W) := by
  have hz : Access e (fun i => (a i).H.table) (fun i => dotWord (a i) (X i) (Y i) 0)
      (fun _ => 0) := by
    constructor
    intro J g f x _ _ _
    exact (Know.zero _).congr (fun _ => by simp [dotWord,partialDot,sumI,residue])
  apply Writes.atTime (D:=5) _ (fun i => accum_cost (a i))
  apply Writes.iterate (r:=fun i => dotTape (a i) (X i) (Y i))
    (τ:=fun i _ => thinWork (a i)) (b:=fun i => 6*(a i).W)
    h.d (Writes.constant h.table hz)
    (fun i => by have := table_space (a i); have := Wp (a i); omega)
  intro J g f j hf hj _ hc
  exact (h.pull hf).step hj (hx.pull hf) (hy.pull hf) hc

theorem PreparedTree.emit (h : PreparedTree e a)
    (hw : ∀ i, Tight (a i) (a i).H.table (treeValues (a i) (X i) (Y i)))
    (hc : Cached e (fun i => (a i).H.table) (fun i => dotTape (a i) (X i) (Y i) (a i).d)) :
    Writes e (fun i => (a i).H.table) (fun i => treeValues (a i) (X i) (Y i))
      (fun i => productWork (a i)) (fun _ => 0) := by
  apply Writes.mono (Writes.batch (t:=fun _ => 0) h.table _) (fun i => by
    simpa [steps] using table_charge (a i))
  intro J g f x hf hx hi
  have hu := Cached.at (r:=fun i => dotWord (a (f i)) (X (f i)) (Y (f i)) (a (f i)).d)
    (hc.pull hf) hx hi
  have hb := h.pull hf
  have hm : RingKnow g (fun i => treeValues (a (f i)) (X (f i)) (Y (f i)) (x i)) := by
    apply Know.congr hu
    intro i; simp only [dotWord,←complete_dot (hi i),hb.width]
  exact hm.signed hb.room (fun i => by rw [hb.width]; exact hw _ _ (hi _))

theorem PreparedTree.write (h : PreparedTree e a)
    (hx : Entries e (fun i => (a i).Q) (fun i => (a i).d) X)
    (hy : Entries e (fun i => (a i).Q) (fun i => (a i).d) Y)
    (hw : ∀ i, Tight (a i) (a i).H.table (treeValues (a i) (X i) (Y i))) :
    Writes e (fun i => (a i).H.table) (fun i => treeValues (a i) (X i) (Y i))
      (fun i => productWork (a i)) (fun i => 9*(a i).W) := by
  apply (h.accum hx hy).usingTable (b:=fun _ => 0) (fun _ => Nat.le_refl _)
    (fun i => by have := table_space (a i); have := Wp (a i); omega)
    (fun _ => table_charge _) (fun _ => table_charge _)
  intro J g f hf hc
  exact (h.pull hf).emit (fun _ => hw _) hc

theorem Timing.writeTree (h : Timing e a)
    (hx : Entries e (fun i => (a i).Q) (fun i => (a i).d) X)
    (hy : Entries e (fun i => (a i).Q) (fun i => (a i).d) Y)
    (hw : ∀ i, Tight (a i) (a i).H.table (treeValues (a i) (X i) (Y i))) :
    Writes e (fun i => (a i).H.table) (fun i => treeValues (a i) (X i) (Y i))
      (fun i => productWork (a i)) (fun i => 12*(a i).W) := by
  have hs i := Nat.le_trans (thin_square (a i)) (thin_W _)
  apply (h.nodeTable.mono (fun i => thin_product (a i))).usingTable
    (b:=fun i => 9*(a i).W)
    (fun i => by have := hs i; have := Wp (a i); omega)
    (fun i => by have := hs i; have := Wp (a i); omega)
    (fun _ => Nat.le_trans (thin_square _) (thin_product _)) (fun _ => table_charge _)
  intro J g f hf hc
  exact PreparedTree.write ⟨h.pull hf,hc⟩ (hx.pull hf) (hy.pull hf) (fun _ => hw _)

end RangeMode.AG
