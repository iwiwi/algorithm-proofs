module

public import RangeMode.AgMaintain

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

variable {I : Type} {e : Env I} {n m s t u z a b : I → Nat}
  {v w : I → Mem} {τ : I → Tape}

/-- A temporary table can be shared by all subsequent subroutines.
Its length need not be known to the caller. The larger of the two
peak allocations suffices. -/
theorem Writes.cache (p : Writes e n v t a)
    (hp : ∀ i, 2*n i+a i≤2*m i+z i)
    (hq : ∀ i, 2*n i+1+b i≤z i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I},
      Refines e g f → Cached g (fun j => n (f j)) (fun j => v (f j)) →
      Writes g (fun j => m (f j)) (fun j => w (f j))
        (fun j => u (f j)) (fun j => b (f j))) :
    Writes e m w (fun i => t i+(u i+(n i+m i))) z := by
  intro J g f l h d hf hz
  have hn : ∀ i, 2*n (f i)≤2*m (f i)+z (f i) :=
    fun i => Nat.le_trans (Nat.le_add_right ..) (hp _)
  have hh := run (hf.trans (hz.cachedRefines hn (fun i => v (f i))))
    (hz.cached hn (fun i => v (f i)))
  exact (p hf (hz.shrink (fun _ => hp _))).seq (hz.use (by
    intro i; have := hq (f i); simp only [id_eq]; omega) hh)

theorem Writes.usingTable (p : Writes e n v t a)
    (hp : ∀ i, 2*n i+a i≤2*m i+z i)
    (hq : ∀ i, 2*n i+1+b i≤z i) (hn : ∀ i, n i≤t i) (hm : ∀ i, m i≤t i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I},
      Refines e g f → Cached g (fun j => n (f j)) (fun j => v (f j)) →
      Writes g (fun j => m (f j)) (fun j => w (f j))
        (fun j => t (f j)) (fun j => b (f j))) :
    Writes e m w t z :=
  (p.cache hp hq run).atTime 4 (by intro i; have := hn i; have := hm i; omega)

/-- Fixed-size state, two buffers. Every pass recovers the previous
state as a random access table and clears the other buffer. -/
theorem Writes.iterate {r : I → Nat → Mem} (hn : Know e n)
    (base : Writes e m (fun i => r i 0) u z)
    (hs : ∀ i, 2*m i+1+b i≤z i)
    (step : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Cached g (fun i => m (f i)) (fun i => r (f i) (j i)) →
      Writes g (fun i => m (f i)) (fun i => r (f i) (j i+1))
        (fun i => τ (f i) (j i)) (fun i => b (f i))) :
    Writes e m (fun i => r i (n i))
      (fun i => u i+(n i+total (n i) (fun j => τ i j+(m i+m i)))) z := by
  intro J g f l h d hf hz
  apply (base hf hz).seq
  let k := fun i => n (f i)
  let v := fun i j => outcome (g.m i) (h i) (d i) (m (f i)) (r (f i) j)
  let i := Iter.i (n:=k)
  have hh := g.keep hz.visible hz.room.mem
    (hz.protect (fun j => m (f j)) (fun j => r (f j) 0))
  apply Act.times (v:=v) (n:=k) (τ:=fun i j => τ (f i) j+(m (f i)+m (f i)))
    (hz.room.replace _) ((hn.pull hf).pull hh) (fun _ => EqTo.refl _ _)
  let a := (g.on i).next Iter.j
  let u := fun q => m (f (i q))
  let w := fun q => r (f (i q)) q.j
  have hr : Refines (g.showing l) (a.showing (l ∘ i)) i :=
    ((g.showing l).on_refines i).trans (Env.next_refines _ _)
  have hj : Know (a.showing (l ∘ i)) Iter.j :=
    Know.bound ((g.showing l).on i) _
  have hp := (hz.on i).next Iter.j
  have hy := hp.cachedRefines (n:=u) (fun _ => Nat.le_add_right ..) w
  have ha := hp.cached (n:=u) (fun _ => Nat.le_add_right ..) w
  have hg := step (hf.trans (hr.trans hy)) (hj.pull hy) Iter.lt ha
  exact hp.use (v:=w) (m:=u) (s:=fun q => b (f (i q))) (fun q => by
    have := hs (f (i q)); dsimp only [u,i] at *; omega) hg

end RangeMode.AG
