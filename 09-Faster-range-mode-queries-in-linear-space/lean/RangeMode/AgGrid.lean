module

public import RangeMode.AgSweepAxis

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Digits Probe

def grid (c : Nat) (v : Nat → Tape) : Tape := fun p => v (p/c) (p%c)

theorem grid_cell {c j : Nat} (v : Nat → Tape) (i : Nat) (hj : j<c) :
    grid c v (i*c+j)=v i j := by
  change v (pair c i j/c) (pair c i j%c)=_
  rw [pair_fst hj,pair_snd hj]

theorem paint_grid (m : Tape) (v : Nat → Tape) (d c i : Nat) :
    paint m d c (fun j => grid c v (i*c+j))=paint m d c (v i) := by
  funext j
  unfold paint
  split
  · exact grid_cell _ _ (by omega)
  rfl

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {l d n c t x : I → Nat} {v : I → Nat → Tape} {V : I → VectorI}

theorem Buffer.part (h : Buffer e d (fun i => n i*c i) (fun i => grid (c i) (v i)))
    (hx : Know e x) (hc : Know e c) (hl : ∀ i, x i<n i) (hp : ∀ i, 0<c i) :
    Buffer e (fun i => d i + x i*c i) c (fun i => v i (x i)) := by
  have hb (i) : d i+x i*c i+c i≤e.seen i := by
    rw [Nat.add_assoc,←Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hl i)) _) (h.fit _)
  have hw : Word e (fun i => d i+x i*c i) :=
    fun i => Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (hp i)) (Nat.le_trans (hb i) (h.room.sees _))
  refine ⟨h.room,(h.base.addr.add (hx.addr.mul hc.addr h.room) h.room).know hw,hb,?_⟩
  intro i j hj
  rw [Nat.add_assoc,h.content i (x i*c i+j) (pair_lt (hl i) hj),grid_cell _ _ hj]

theorem Region.grid (h : Region e l d (fun i => n i*c i))
    (hn : Know (e.showing l) n) (hc : Know (e.showing l) c) (hp : ∀ i, 0<c i)
    (row : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines (e.showing l) (g.showing (first d c f j)) f →
      Know (g.showing (first d c f j)) j → (∀ i, j i<n (f i)) →
      Buffer (g.showing (first d c f j)) (d ∘ f) (fun i => j i*c (f i))
        (fun i => AG.grid (c (f i)) (v (f i))) →
      Region g (first d c f j) (first d c f j) (c ∘ f) →
      Act g (fill g (first d c f j) (c ∘ f) (fun i => v (f i) (j i))) (fun i => t (f i))) :
    Act e (fill e d (fun i => n i*c i) (fun i => AG.grid (c i) (v i)))
      (fun i => steps (n i) (t i)) := by
  apply Act.mono (s:=fun i => steps (n i) (t i))
    (t:=fun i => n i+total (n i) (fun _ => t i))
  · apply h.slices (τ:=fun i _ => t i) hn hc hp
    constructor
    intro J g f j hf hj hl hb hr
    apply (row hf hj hl hb hr).congr
    intro i
    unfold fill
    simp only [Function.comp_apply,paint_grid]
    exact EqTo.refl _ _
  intro i
  rw [steps,total_const,Nat.mul_succ]; omega

def encode (e : Env I) (v : I → VectorI) := fun i j => residue (e.a i).w (v i j)

theorem Buffer.int (h : Buffer e d n (encode e V)) (t : I → Nat) :
    Values e n V t := by
  constructor
  intro J g f j hf hj hl
  apply (((h.pull hf).get hj hl).eval _).congr
  intro i
  rw [hf.same]; rfl

theorem Region.eval (h : Region e l d n) (hv : Values (e.showing l) n V t) :
    Act e (fill e d n (encode e V)) (fun i => steps (n i) (t i)) := by
  apply (h.tabulate (v:=encode e V) (τ:=fun i _ => t i) _).mono
  · intro i; rw [steps,total_const,Nat.mul_succ]; omega
  constructor
  intro J g f j hf hj hl
  apply Eval.congr (hv.get hf hj hl)
  intro i
  rw [hf.same]; rfl

theorem Buffer.congr {u w : I → Tape} (h : Buffer e d n u) (he : ∀ i, u i=w i) :
    Buffer e d n w := funext he ▸ h

theorem Values.congr {u : I → VectorI} (h : Values e n V t)
    (he : ∀ i j, j<n i → V i j=u i j) : Values e n u t :=
  ⟨fun hf hx hi => (h.get hf hx hi).congr (fun i => he _ _ (hi i))⟩

theorem Values.resize {m : I → Nat} (h : Values e n V t) (he : ∀ i, m i=n i) :
    Values e m V t := funext he ▸ h

theorem Buffer.cast {m : I → Nat} {u : I → Tape} (h : Buffer e d n u) (he : ∀ i, m i=n i) :
    Buffer e d m u := funext he ▸ h

end RangeMode.AG
