module

public import RangeMode.AgWriteHeader

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

/-- Constant-time reads backed by a previously constructed table. -/
structure Cached {I : Type} (e : Env I) (n : I → Nat) (v : I → Mem) : Prop where
  length : Know e n
  reader : Reader e (fun i => Fine.read (Fine.saveArray (n i) (v i)))

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {l h d n x z : I → Nat} {v : I → Mem}

theorem Cached.pull (p : Cached e n v) (hf : Refines e g f) :
    Cached g (fun j => n (f j)) (fun j => v (f j)) :=
  ⟨p.length.pull hf,p.reader.pull hf⟩

theorem Cached.cell (p : Cached e n v) (hx : Know e x) (hi : ∀ i, x i<n i) :
    Integer e (fun i => v i (x i)) :=
  (p.reader.read hx).congr (fun i => Fine.reads _ _ _ (hi i))

theorem Cached.nat (p : Cached e n v) (hx : Know e x) (hi : ∀ i, x i<n i) :
    Know e (fun i => (v i (x i)).toNat) := (p.cell hx hi).pos

theorem Cached.at {r : I → Tape} (p : Cached e n (fun i j => (r i j : Int)))
    (hx : Know e x) (hi : ∀ i, x i<n i) : Know e (fun i => r i (x i)) :=
  p.nat hx hi

def cacheEnd (d n : I → Nat) := fun i => d i+2*n i

def cacheEnv (e : Env I) (h d n : I → Nat) (v : I → Mem) :=
  (e.replace (output e h d n v)).showing (cacheEnd d n)

theorem Zone.cachedRefines (p : Zone e l h d z) (hn : ∀ i, 2*n i≤z i) (v : I → Mem) :
    Refines (e.showing l) (cacheEnv e h d n v) id := by
  apply (e.hold (p.protect n v)).trans
  apply (p.room.replace _).widen
  · intro i; unfold cacheEnd; have := p.before i; have := p.frozen i; omega
  exact fun i => Nat.le_of_lt ((p.shrink hn).fit i)

theorem Zone.cached (p : Zone e l h d z) (hn : ∀ i, 2*n i≤z i) (v : I → Mem) :
    Cached (cacheEnv e h d n v) n v := by
  have hf := p.cachedRefines hn v
  have hg := p.prefix.pull hf
  have hx : Know (cacheEnv e h d n v) n := by
    have hh : ∀ i, h i<cacheEnd d n i :=
      fun i => Nat.lt_of_lt_of_le (p.before i) (Nat.le_add_right ..)
    exact (hg.load (p.header.pull hf) hh).congr (fun _ => by
      simp [cacheEnv,Env.showing,Env.replace,output,outcome,put])
  have hb : Loaded (cacheEnv e h d n v) d (fun i => Fine.saveArray (n i) (v i)) := by
    refine ⟨hg,p.dest.pull hf,hx.congr (by simp [Fine.saveArray]),?_,?_⟩
    · intro i; change _≤d i+2*n i; simp [Fine.saveArray]
    intro i j hj
    simp only [Fine.saveArray,Array.size_ofFn] at hj
    change outcome (e.m i) (h i) (d i) (n i) (v i) (d i+j)=_
    rw [outcome,put,ite_eq_right (by have := p.before i; omega),paint_take hj]
    exact (coded_agree (Fine.reads _ _) hj).symm
  exact ⟨hx,hb.reader⟩

end RangeMode.AG
