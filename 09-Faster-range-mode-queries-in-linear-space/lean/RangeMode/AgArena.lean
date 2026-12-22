module

public import RangeMode.AgIndexBudget

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- A known, initially zero interval. Refinement may add arbitrary
registers, or expose additional memory after this interval. -/
structure Scratch {I : Type} (e : Env I) (l n : I → Nat) : Prop where
  room : Room e
  base : Know (e.showing l) l
  low : ∀ i, (e.a i).lo≤l i
  fit : ∀ i, l i+n i≤e.seen i
  zero : ∀ i j, j<n i → e.m i (l i+j)=0

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {l n m d x t : I → Nat} {u v : I → Tape}

theorem Scratch.visible (h : Scratch e l n) : ∀ i, l i≤e.seen i :=
  fun i => Nat.le_trans (Nat.le_add_right ..) (h.fit i)

theorem Scratch.short (h : Scratch e l n) (hf : Refines e g f) :
    Refines (e.showing l) (g.showing (fun i => l (f i))) f := hf.visible h.visible

theorem Scratch.pull (h : Scratch e l n) (hf : Refines e g f) :
    Scratch g (fun i => l (f i)) (fun i => n (f i)) := by
  refine ⟨h.room.pull hf,h.base.pull (h.short hf),fun i => by rw [hf.same]; exact h.low _,
    fun i => Nat.le_trans (h.fit _) (hf.seen i),?_⟩
  intro i j hj
  rw [hf.mem i _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (h.fit _))]
  exact h.zero _ _ hj

theorem Scratch.freeze (h : Scratch e l n) : Refines (e.showing l) e id :=
  e.showing_refines l h.visible h.room.mem

theorem Scratch.reserve (h : Scratch e l n) (hm : ∀ i, m i≤n i) :
    Scratch e l m :=
  ⟨h.room,h.base,h.low,fun i => Nat.le_trans (Nat.add_le_add_left (hm i) _) (h.fit i),
    fun _ _ hj => h.zero _ _ (Nat.lt_of_lt_of_le hj (hm _))⟩

theorem Scratch.region (h : Scratch e l n) (hn : Know (e.showing l) n) : Region e l l n :=
  ⟨h.room,h.low,fun _ => Nat.le_refl _,h.fit,h.base,hn⟩

def beside (n : Nat) (u v : Tape) : Tape := fun i => if i<n then u i else v (i-n)

theorem fill_pair (e : Env I) (d n m : I → Nat) (u v : I → Tape) :
    fill (e.replace (fill e d n u)) (fun i => d i+n i) m v =
    fill e d (fun i => n i+m i) (fun i => beside (n i) (u i) (v i)) := by
  funext i j
  simp only [fill,Env.replace,paint,beside]
  split
  · rw [ite_eq_left (by omega),ite_eq_right (by omega),Nat.sub_sub]
  split
  · rw [ite_eq_left (by omega),ite_eq_left (by omega)]
  rw [ite_eq_right (by omega)]

theorem Region.left (h : Region e l d (fun i => n i+m i)) (hn : Know (e.showing l) n) :
    Region e l d n :=
  ⟨h.room,h.low,h.before,fun i => Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right ..) _)
    (h.fit i),h.base,hn⟩

theorem Region.right (h : Region e l d (fun i => n i+m i))
    (hn : Know (e.showing l) n) (hm : Know (e.showing l) m)
    (hp : ∀ i, 0<m i) (u : I → Tape) :
    Region (e.replace (fill e d n u)) l (fun i => d i+n i) m := by
  have hf := ((h.left hn).intact u).visible (n:=l) (fun _ => Nat.le_refl _)
  have he (i) : d i+n i+m i≤e.seen i := by rw [Nat.add_assoc]; exact h.fit i
  have hw : Word (e.showing l) (fun i => d i+n i) :=
    fun i => Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (hp i)) (Nat.le_trans (he i) (h.room.sees _))
  exact ⟨h.room.replace _,fun i => Nat.le_trans (h.low i) (Nat.le_add_right ..),
    fun i => Nat.le_trans (h.before i) (Nat.le_add_right ..), he, (h.base.add hn hw).pull hf,
    hm.pull hf⟩

theorem Buffer.left (h : Buffer e d (fun i => n i+m i)
    (fun i => beside (n i) (u i) (v i))) : Buffer e d n u := by
  refine ⟨h.room,h.base,fun i => Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right ..) _)
    (h.fit i),?_⟩
  intro i j hj
  rw [h.content i _ (Nat.lt_of_lt_of_le hj (Nat.le_add_right ..)),beside,ite_eq_left hj]

theorem Buffer.right (h : Buffer e d (fun i => n i+m i)
    (fun i => beside (n i) (u i) (v i))) (hn : Know e n) (hp : ∀ i, 0<m i) :
    Buffer e (fun i => d i+n i) m v := by
  have he (i) : d i+n i+m i≤e.seen i := by rw [Nat.add_assoc]; exact h.fit i
  refine ⟨h.room,h.base.add hn (fun i => Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (hp i))
    (Nat.le_trans (he i) (h.room.sees _))),he,?_⟩
  intro i j hj
  rw [Nat.add_assoc,h.content i _ (Nat.add_lt_add_left hj _),beside,ite_eq_right (by omega),
    Nat.add_sub_cancel_left]

end RangeMode.AG
