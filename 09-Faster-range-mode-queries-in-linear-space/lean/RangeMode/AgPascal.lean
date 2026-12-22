module

public import RangeMode.AgEntries

@[expose] public section

namespace RangeMode.AG
open RAM

/-- Rectangular DP with a weighted Pascal recurrence. The first
column is supplied as a scalar routine. No header reads are assumed. -/
structure Recurrence {I : Type} (e : Env I) (n : I → Nat) (v : I → Nat → Tape)
    (a b c : I → Nat) : Prop where
  N : Know e n
  pos : ∀ i, 0<n i
  A : Know e a
  B : Know e b
  C : Know e c
  first : Access e n (fun i j => v i j 0) (fun _ => 0)
  edge : ∀ i j, v i 0 (j+1) = c i
  step : ∀ i j k, v i (j+1) (k+1)=a i*v i j (k+1)+b i*v i j k
  word : ∀ i j k, j<n i → k<n i → v i j k<2^(e.a i).w

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {n a b c j k d l : I → Nat} {v : I → Nat → Tape}

theorem Recurrence.pull (h : Recurrence e n v a b c) (hf : Refines e g f) :
    Recurrence g (fun i => n (f i)) (fun i => v (f i)) (fun i => a (f i))
      (fun i => b (f i)) (fun i => c (f i)) :=
  ⟨h.N.pull hf,fun _ => h.pos _,h.A.pull hf,h.B.pull hf,h.C.pull hf,
    ⟨fun hg hx hi => h.first.get (hf.trans hg) hx hi⟩,fun _ => h.edge _,fun _ => h.step _,
    fun i j k hj hk => by rw [hf.same]; exact h.word _ _ _ hj hk⟩

theorem Recurrence.inner (h : Recurrence e n v a b c) (hj : Know e j) (hk : Know e k)
    (hj0 : ∀ i, 0<j i) (hk0 : ∀ i, 0<k i) (hjn : ∀ i, j i<n i) (hkn : ∀ i, k i<n i)
    (r : Buffer e d (fun i => j i*n i) (fun i => grid (n i) (v i))) :
    Know e (fun i => v i (j i) (k i)) := by
  have hp := r.part (hj.sub r.room.one) h.N
    (fun i => Nat.sub_lt (hj0 i) (by decide)) h.pos
  have hx := hp.get hk hkn
  have hy := hp.get (hk.sub r.room.one)
    (fun i => Nat.lt_of_le_of_lt (Nat.sub_le ..) (hkn i))
  have he (i) : v i (j i) (k i) =
      a i*v i (j i-1) (k i)+b i*v i (j i-1) (k i-1) := by
    have := h.step i (j i-1) (k i-1)
    rwa [Nat.sub_add_cancel (hj0 i),Nat.sub_add_cancel (hk0 i)] at this
  have hw : Word e (fun i => a i*v i (j i-1) (k i)+b i*v i (j i-1) (k i-1)) :=
    fun i => by dsimp only; rw [←he]; exact h.word i _ _ (hjn i) (hkn i)
  exact ((h.A.mul hx (hw.le (fun _ => Nat.le_add_right ..))).add
    (h.B.mul hy (hw.le (fun _ => Nat.le_add_left ..))) hw).congr (fun i => (he i).symm)

theorem Recurrence.cell (h : Recurrence e n v a b c) (hj : Know e j) (hk : Know e k)
    (hjn : ∀ i, j i<n i) (hkn : ∀ i, k i<n i)
    (r : Buffer e d (fun i => j i*n i) (fun i => grid (n i) (v i))) :
    Know e (fun i => v i (j i) (k i)) := by
  apply Know.casesLE hk (Know.zero e)
  · have hf := e.on_refines (Subtype.val (p:=fun i => k i≤0))
    apply Know.congr (h.first.get hf (hj.pull hf) (fun i => hjn i.val))
    intro i; rw [Nat.eq_zero_of_le_zero i.property]
  have hf := e.on_refines (Subtype.val (p:=fun i => 0<k i))
  apply Know.casesLE (hj.pull hf) (Know.zero _)
  · apply ((h.C.pull hf).cut _).congr
    intro i
    have ht := h.edge i.val.val (k i.val.val-1)
    rw [Nat.sub_add_cancel i.val.property] at ht
    rw [Nat.eq_zero_of_le_zero i.property]; exact ht.symm
  have hu := hf.trans ((e.cut (fun i => 0<k i)).on_refines
    (Subtype.val (p:=fun i => 0<j i.val)))
  exact (h.pull hu).inner (hj.pull hu) (hk.pull hu) (fun i => i.property)
    (fun i => i.val.property) (fun _ => hjn _) (fun _ => hkn _) (r.pull hu)

theorem Region.constant {u : I → Tape} (h : Region e l d n)
    (hu : Access (e.showing l) n u (fun _ => 0)) : Act e (fill e d n u) n := by
  apply (h.tabulate hu).mono
  intro i; simp [Probe.total_const]

theorem Recurrence.build (h : Recurrence (e.showing l) n v a b c)
    (u : Region e l d (fun i => n i*n i)) :
    Act e (fill e d (fun i => n i*n i) (fun i => grid (n i) (v i)))
      (fun i => steps (n i) (n i)) := by
  apply u.grid (t:=n) h.N h.N h.pos
  intro J g f j hf hj hl hb hr
  apply hr.constant
  constructor
  intro K z F k hF hk hk'
  exact (h.pull (hf.trans hF)).cell (hj.pull hF) hk (fun i => hl (F i)) hk' (hb.pull hF)

theorem Recurrence.get (h : Recurrence (e.showing l) n v a b c)
    (s : Scratch e l (fun i => n i*n i)) (hw : Word e (fun i => n i*n i))
    (hj : Know e j) (hk : Know e k)
    (hjn : ∀ i, j i<n i) (hkn : ∀ i, k i<n i) :
    Eval e (fun i => v i (j i) (k i)) (fun i => steps (n i) (n i)) := by
  -- Bind both indices before the table overwrites any scratch words.
  apply (hj.eval _).thenEval
  apply ((hk.next j).eval _).thenEval
  let E := (e.next j).next k
  have hf : Refines e E id := (e.next_refines j).trans ((e.next j).next_refines k)
  have he := (s.pull hf).region ((h.N.mul h.N hw).pull (s.short hf))
  apply he.release (s.pull hf).zero (fun _ => Nat.mul_le_mul_left _ (Nat.le_succ _))
    ((h.pull (s.short hf)).build he)
  have hu := he.intact (fun i => grid (n i) (v i))
  have hh := (s.short hf).trans hu
  have hy : Know (E.showing l) k := Know.bound ((e.next j).showing l) k
  have hx : Know (E.showing l) j := (Know.bound (e.showing l) j).next k
  have ht := (he.buffer (fun i => grid (n i) (v i))).part (hx.pull hu) (h.N.pull hh) hjn h.pos
  exact (ht.get (hy.pull hu) hkn).eval _

end RangeMode.AG
