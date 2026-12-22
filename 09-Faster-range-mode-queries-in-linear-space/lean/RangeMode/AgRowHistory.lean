module

public import RangeMode.AgPhaseCosts

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Digits

structure KnownRows {I : Type} (e : Env I) (n m : I → Nat) (v : I → Nat → Mem) : Prop where
  rows : Know e n
  cols : Know e m
  cell : ∀ {J : Type} {g : Env J} {f : J → I} {j x : J → Nat}, Refines e g f →
    Know g j → (∀ i, j i<n (f i)) → Know g x → (∀ i, x i<m (f i)) →
    Integer g (fun i => v (f i) (j i) (x i))

def rowsTo (v : Nat → Mem) (j y k : Nat) := if y<j then v y k else 0

theorem rowsTo_put (v : Nat → Mem) (j y k : Nat) :
    (if y=j then v j k else rowsTo v j y k)=rowsTo v (j+1) y k := by
  by_cases h : y=j
  · subst y; simp [rowsTo]
  rw [ite_eq_right h]
  unfold rowsTo; simp only [show y<j+1 ↔ y<j by omega]

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {n m j k t s : I → Nat} {v : I → Nat → Mem} {x y : I → Int}

theorem KnownRows.pull (p : KnownRows e n m v) (hf : Refines e g f) :
    KnownRows g (fun i => n (f i)) (fun i => m (f i)) (fun i => v (f i)) :=
  ⟨p.rows.pull hf,p.cols.pull hf,fun hh => p.cell (hf.trans hh)⟩

theorem Cached.rows (p : Cached e (fun i => n i*m i) (fun i => pack (m i) (v i)))
    (he : Room e) (hn : Know e n) (hm : Know e m) : KnownRows e n m v := by
  refine ⟨hn,hm,?_⟩
  intro J g f y k hf hy hi hk hl
  apply ((p.pull hf).atAddress (hy.addr.pair hk.addr (hm.pull hf).addr (he.pull hf))
    (fun i => pair_lt (hi i) (hl i))).congr
  intro i; rw [pack,pair_fst (hl i),pair_snd (hl i)]

theorem KnownRows.past (p : KnownRows e n m (fun i => rowsTo (v i) (j i)))
    (hj : Know e j) (hi : ∀ i, j i≤n i) : KnownRows e j m v := by
  refine ⟨hj,p.cols,?_⟩
  intro J g f y k hf hy hl hk hb
  apply (p.cell hf hy (fun i => Nat.lt_of_lt_of_le (hl i) (hi _)) hk hb).congr
  intro i; rw [rowsTo,ite_eq_left (hl i)]

theorem Integer.eqIf (hj : Know e j) (hk : Know e k) (hx : Integer e x) (hy : Integer e y) :
    Integer e (fun i => if j i=k i then x i else y i) :=
  ⟨(hj.eqIf hk hx.pos hy.pos).congr (fun _ => by split <;> rfl),
    (hj.eqIf hk hx.neg hy.neg).congr (fun _ => by split <;> rfl)⟩

end RangeMode.AG
