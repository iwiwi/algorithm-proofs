module

public import RangeMode.AgRegion

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

theorem paint_adjacent (m v : Tape) (d n t : Nat) :
    paint (paint m d n v) (d+n) t (fun j => v (n+j)) = paint m d (n+t) v := by
  funext i
  unfold paint
  split
  · rename_i h
    dsimp only
    rw [ite_eq_left (by omega),show n+(i-(d+n))=i-d by omega]
  split <;> split <;> first | rfl | omega

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {l d b n c : I → Nat}
  {v : I → Tape} {τ : I → Nat → Nat}

theorem Refines.short (h : Refines e g f) {k : J → Nat}
    (hl : ∀ j, e.seen (f j)≤k j) (hu : ∀ j, k j≤g.seen j) :
    Refines e (g.showing k) f := by
  refine ⟨h.size,h.same,hl,fun j hh => Nat.le_trans (hu j) (h.top j hh),h.mem,?_⟩
  intro j r m hr
  have hh := h.ready j r (g.m j) ⟨hr.regs,EqTo.refl _ _⟩
  exact ⟨hh.regs,(hr.mem.weaken (hl j)).trans (h.mem j)⟩

def first (d c : I → Nat) (f : J → I) (j : J → Nat) :=
  fun i => d (f i)+j i*c (f i)

/-- In an outer loop the inner code may read all earlier rows, with
one new region to write. Its constant is chosen before the loop. -/
structure Slices (e : Env I) (l d n c : I → Nat) (v : I → Tape)
    (τ : I → Nat → Nat) : Prop where
  row : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
    Refines (e.showing l) (g.showing (first d c f j)) f →
    Know (g.showing (first d c f j)) j → (∀ i, j i<n (f i)) →
    Buffer (g.showing (first d c f j)) (d ∘ f) (fun i => j i*c (f i)) (v ∘ f) →
    Region g (first d c f j) (first d c f j) (c ∘ f) →
    Act g (fill g (first d c f j) (c ∘ f) (fun i x => v (f i) (j i*c (f i)+x)))
      (fun i => τ (f i) (j i))

theorem Region.slices (h : Region e l d (fun i => n i*c i))
    (hn : Know (e.showing l) n) (hc : Know (e.showing l) c)
    (hp : ∀ i, 0<c i) (s : Slices e l d n c v τ) :
    Act e (fill e d (fun i => n i*c i) v) (fun i => n i+total (n i) (τ i)) := by
  let a := fun i j => paint (e.m i) (d i) (j*c i) (v i)
  apply Act.times (v:=a) (τ:=τ) h.room (hn.pull h.fixed)
  · intro i; simp only [a,Nat.zero_mul,paint_zero]; exact EqTo.refl _ _
  let F := (Iter.i : Iter n → I)
  let D := first d c F Iter.j
  let G := e.stage n a
  have room := h.room.stage n a
  have bound (p : Iter n) : D p+c p.i ≤ G.seen p := by
    unfold D first F
    rw [Nat.add_assoc,←Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ p.lt) _) (h.fit _)
  have below (p : Iter n) : D p < G.seen p :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (hp p.i)) (bound p)
  have hf := e.stage_refines n a h.visible h.room.mem (fun i _ _ => paint_prefix (h.before i))
  have hu := hf.short (k:=D) (fun p => Nat.le_trans (h.before p.i) (Nat.le_add_right ..))
    (fun p => Nat.le_of_lt (below p))
  have r := room.showing (fun p => Nat.le_of_lt (below p))
  have hj : Know (G.showing D) Iter.j := Know.bound (((e.on F).replace (fun p => a p.i p.j)).showing D) Iter.j
  have wk : Word (G.showing D) D := fun p => Nat.lt_of_lt_of_le (below p) (room.sees p)
  have hd := h.base.pull hu
  have hw := (hd.addr.add (hj.addr.mul (hc.pull hu).addr r) r).know wk
  have prev : Buffer (G.showing D) (d ∘ F) (fun p => p.j*c p.i) (v ∘ F) :=
    ⟨r,hd,fun _ => Nat.le_refl _,fun _ _ ht => paint_take ht⟩
  apply (s.row (g:=G) hu hj (fun p => p.lt) prev
    ⟨room,fun p => Nat.le_trans (h.low p.i) (Nat.le_add_right ..),
      fun _ => Nat.le_refl _,bound,hw,hc.pull hu⟩).congr
  intro p
  change EqTo _ (paint (paint (e.m p.i) (d p.i) (p.j*c p.i) (v p.i))
    (d p.i+p.j*c p.i) (c p.i) (fun j => v p.i (p.j*c p.i+j)))
    (paint (e.m p.i) (d p.i) ((p.j+1)*c p.i) (v p.i))
  rw [paint_adjacent,Nat.succ_mul]
  exact EqTo.refl _ _

end RangeMode.AG
