module

public import RangeMode.AgCycle

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

def paint (m : Tape) (d n : Nat) (v : Tape) : Tape :=
  fun i => if d≤i ∧ i<d+n then v (i-d) else m i

theorem paint_take {m v : Tape} {d n i : Nat} (hi : i<n) :
    paint m d n v (d+i) = v i := by
  rw [paint,ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem paint_prefix {m v : Tape} {l d n : Nat} (hl : l≤d) :
    EqTo l (paint m d n v) m := by
  intro i hi; rw [paint,ite_eq_right (by omega)]

theorem paint_zero (m v : Tape) (d : Nat) : paint m d 0 v = m := by
  funext i; rw [paint,ite_eq_right (by omega)]

theorem paint_succ (m v : Tape) (d n : Nat) :
    put (paint m d n v) (d+n) (v n) = paint m d (n+1) v := by
  funext i; unfold paint put
  by_cases h : i=d+n
  · subst i; simp
  simp only [ite_eq_right h]
  split <;> split <;> first | rfl | omega

theorem paint_return {m v w : Tape} {d n : Nat} (h : ∀ j<n, m (d+j)=w j) :
    paint (paint m d n v) d n w = m := by
  funext i
  unfold paint
  split
  · rw [←h _ (by omega),Nat.add_sub_cancel' (by omega)]
  rfl

variable {I : Type} {e : Env I} {l d n x t : I → Nat} {v w : I → Tape}
  {τ : I → Nat → Nat}

/-- Registers and memory before l can be used while filling d through
d+n. Distinguishing l from d permits several temporary arrays. -/
structure Region (e : Env I) (l d n : I → Nat) : Prop where
  room : Room e
  low : ∀ i, (e.a i).lo≤d i
  before : ∀ i, l i≤d i
  fit : ∀ i, d i+n i≤e.seen i
  base : Know (e.showing l) d
  length : Know (e.showing l) n

def fill (e : Env I) (d n : I → Nat) (v : I → Tape) := fun i => paint (e.m i) (d i) (n i) (v i)

theorem Region.visible (h : Region e l d n) : ∀ i, l i ≤ e.seen i :=
  fun i => Nat.le_trans (h.before i) (Nat.le_trans (Nat.le_add_right ..) (h.fit i))

theorem Region.fixed (h : Region e l d n) : Refines (e.showing l) e id :=
  e.showing_refines l h.visible h.room.mem

theorem Region.intact (h : Region e l d n) (v : I → Tape) :
    Refines (e.showing l) (e.replace (fill e d n v)) id :=
  e.keep h.visible h.room.mem (fun i => paint_prefix (h.before i))

theorem Region.over (h : Region e l d n) (v : I → Tape) :
    Region (e.replace (fill e d n v)) l d n := by
  have hh := (h.intact v).visible (n:=l) (fun _ => Nat.le_refl _)
  exact ⟨h.room.replace _,h.low,h.before,h.fit,h.base.pull hh,h.length.pull hh⟩

theorem Region.tabulate (h : Region e l d n) (hv : Each (e.showing l) n v τ) :
    Act e (fill e d n v) (fun i => n i+total (n i) (τ i)) := by
  let a := fun i j => paint (e.m i) (d i) j (v i)
  apply Act.times (v:=a) (τ:=τ) h.room (h.length.pull h.fixed)
  · intro i; rw [show a i 0=e.m i from paint_zero ..]; exact EqTo.refl _ _
  let g := e.stage n a
  have hf := e.stage_refines n a h.visible h.room.mem (fun i _ _ => paint_prefix (h.before i))
  have hd := h.base.pull hf
  have hj := Know.counter e n a
  have he := h.room.stage n a
  have bound (p : Iter n) : d p.i+p.j < g.seen p :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left p.lt _) (h.fit p.i)
  have hx := hd.add hj (fun p => Nat.lt_of_lt_of_le (bound p) (he.sees _))
  have hy := hv.get hf hj (fun p => p.lt)
  apply (Act.write he hx hy (fun p => Nat.le_trans (h.low p.i) (Nat.le_add_right ..)) bound).congr
  intro p
  change EqTo _ (put (paint (e.m p.i) (d p.i) p.j (v p.i)) _ _) _
  rw [paint_succ]
  exact EqTo.refl _ _

theorem Region.fast (h : Region e l d n) (hv : Instant (e.showing l) v) :
    Act e (fill e d n v) n := by
  apply (h.tabulate (τ:=fun _ _ => 0) ⟨fun hf hx _ => hv.get hf hx⟩).mono
  intro i; simp [total_const]

theorem Room.showing (he : Room e) (hl : ∀ i, l i≤e.seen i) : Room (e.showing l) :=
  ⟨he.width,fun i => Nat.le_trans (hl i) (he.mem i),he.high⟩

theorem Region.clear (h : Region e l d n) (v : I → Tape)
    (hz : ∀ i j, j<n i → e.m i (d i+j)=0) :
    Act (e.replace (fill e d n v)) e.m n := by
  apply ((h.over v).fast (v:=fun _ _ => 0) ⟨fun _ _ => Know.zero _⟩).congr
  intro i
  unfold fill Env.replace
  dsimp only
  rw [paint_return (hz i)]
  exact EqTo.refl _ _

theorem Region.release (h : Region e l d n)
    (hz : ∀ i j, j<n i → e.m i (d i+j)=0) (hn : ∀ i, n i≤t i)
    (run : Act e (fill e d n v) t) (use : Eval (e.replace (fill e d n v)) x t) :
    Eval e x t := run.scratch use ((h.clear v hz).mono hn)

/-- A visible, contiguous array of words with known starting address.
The length bounds the legal argument to a load. -/
structure Buffer (e : Env I) (d n : I → Nat) (v : I → Tape) : Prop where
  room : Room e
  base : Know e d
  fit : ∀ i, d i+n i ≤ e.seen i
  content : ∀ i j, j<n i → e.m i (d i+j)=v i j

theorem Region.buffer (h : Region e l d n) (v : I → Tape) :
    Buffer (e.replace (fill e d n v)) d n v :=
  ⟨h.room.replace _, h.base.pull (h.intact v), h.fit, fun _ _ hj => paint_take hj⟩

theorem Buffer.pull {J : Type} {g : Env J} {f : J → I} (h : Buffer e d n v)
    (hf : Refines e g f) :
    Buffer g (fun j => d (f j)) (fun j => n (f j)) (fun j => v (f j)) := by
  refine ⟨h.room.pull hf,h.base.pull hf,fun j => Nat.le_trans (h.fit _) (hf.seen j),?_⟩
  intro j u hu
  exact (hf.mem j _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu _) (h.fit _))).trans
    (h.content _ _ hu)

theorem Buffer.get (h : Buffer e d n v) (hx : Know e x) (hn : ∀ i, x i<n i) :
    Know e (fun i => v i (x i)) := by
  have hb (i) : d i+x i<e.seen i :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hn i) _) (h.fit i)
  exact (h.room.load (h.base.add hx (fun i => Nat.lt_of_lt_of_le (hb i) (h.room.sees i))) hb).congr
    (fun i => h.content i _ (hn i))

end RangeMode.AG
