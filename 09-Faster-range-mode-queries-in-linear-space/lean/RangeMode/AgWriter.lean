module

public import RangeMode.AgZone

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {l h d x y z n m s t u : I → Nat} {v w : I → Mem} {r : I → Tape}

/-- Compute a signed table and its length. Time t is measured up to a
uniform multiplicative constant. The additional s words are available
in a zero state and must be restored. -/
def Writes (e : Env I) (n : I → Nat) (v : I → Mem) (t s : I → Nat) : Prop :=
  ∀ ⦃J : Type⦄ ⦃g : Env J⦄ ⦃f : J → I⦄ ⦃l h d : J → Nat⦄,
    Refines e (g.showing l) f →
    Zone g l h d (fun i => 2*n (f i)+s (f i)) →
    Act g (output g h d (fun i => n (f i)) (fun i => v (f i))) (fun i => t (f i))

theorem Writes.pull (p : Writes e n v t s) (hf : Refines e g f) :
    Writes g (fun j => n (f j)) (fun j => v (f j)) (fun j => t (f j)) (fun j => s (f j)) :=
  fun _ _ _ _ _ _ hg => p (hf.trans hg)

theorem Writes.atTime (p : Writes e n v t s) (D : Nat) (ht : ∀ i, t i+1≤D*(u i+1)) :
    Writes e n v u s :=
  fun _ _ _ _ _ _ hf hz => (p hf hz).atTime D (fun _ => ht _)

theorem Writes.mono (p : Writes e n v t s) (ht : ∀ i, t i≤u i) : Writes e n v u s :=
  fun _ _ _ _ _ _ hf hz => (p hf hz).mono (fun _ => ht _)

theorem Writes.space (p : Writes e n v t s) (hs : ∀ i, s i≤x i) : Writes e n v t x :=
  fun _ _ _ _ _ _ hf hz => p hf (hz.shrink (fun _ => Nat.add_le_add_left (hs _) _))

theorem Writes.resize (p : Writes e n v t s) (he : ∀ i, n i=m i) : Writes e m v t s :=
  funext he ▸ p

theorem coded_agree {j a : Nat} {v w : Mem} (he : Agrees a v w) (hj : j<2*a) :
    coded v j=coded w j := by
  unfold coded; rw [he _ (by omega)]

theorem Writes.congr (p : Writes e n v t s) (he : ∀ i, Agrees (n i) (v i) (w i)) :
    Writes e n w t s := by
  intro J g f l h d hf hz
  apply (p hf hz).congr
  intro i j _
  simp only [output,outcome,put,paint]
  split
  · rfl
  split
  · exact coded_agree (he _) (by omega)
  rfl

theorem Zone.cut (p : Zone e l h d z) (P : I → Prop) :
    Zone (e.cut P) (fun i => l i.val) (fun i => h i.val) (fun i => d i.val)
      (fun i => z i.val) :=
  ⟨p.room.cut _,p.header.cut _,p.dest.cut _,fun _ => p.low _,fun _ => p.frozen _,
    fun _ => p.before _,fun _ => p.fit _,fun _ => p.blank _⟩

theorem Writes.casesLE (hx : Know e x) (hy : Know e y)
    (hl : Writes (e.cut (fun i => x i ≤ y i)) (fun j => n j.val) (fun j => v j.val)
      (fun j => t j.val) (fun j => s j.val))
    (hr : Writes (e.cut (fun i => y i < x i)) (fun j => n j.val) (fun j => v j.val)
      (fun j => t j.val) (fun j => s j.val)) : Writes e n v t s := by
  intro J g f l h d hf hz
  apply Act.casesLE ((hx.pull hf).pull hz.fixed) ((hy.pull hf).pull hz.fixed)
  · exact hl (g:=g.cut (fun i => x (f i)≤y (f i))) (l:=fun j => l j.val)
      (f:=fun j => ⟨f j.val,j.property⟩) (hf.cutOf (Q:=fun i => x (f i)≤y (f i)) (fun _ h => h)) (hz.cut _)
  exact hr (g:=g.cut (fun i => y (f i)<x (f i))) (l:=fun j => l j.val)
      (f:=fun j => ⟨f j.val,j.property⟩) (hf.cutOf (Q:=fun i => y (f i)<x (f i)) (fun _ h => h)) (hz.cut _)

theorem Writes.pin (hx : Eval e x t)
    (k : ∀ {J : Type} {g : Env J} {f : J → I}, Refines e g f → Know g (fun j => x (f j)) →
      Writes g (fun j => n (f j)) (fun j => v (f j)) (fun j => t (f j)) (fun j => s (f j))) : Writes e n v t s := by
  intro J g f l h d hf hz
  apply ((hx.pull hf).pull hz.fixed).act
  exact k (hf.trans ((g.showing l).next_refines (fun i => x (f i)))) (Know.bound _ _) (Refines.refl _) (hz.next _)

theorem Zone.finalize (p : Zone e l h d (fun i => 2*n i+s i)) (hn : Know (e.showing l) n)
    (hw : Act e (fill e d (fun i => 2*n i) (fun i => coded (v i))) t) :
    Act e (output e h d n v) t := by
  have hr := p.region (p.prefix.two.mul hn (p.sized (by intro i; omega)))
    (fun _ => Nat.le_add_right ..)
  have hf := hr.intact (fun i => coded (v i))
  exact hw.thenDo (Act.write (p.room.replace _) (p.header.pull hf) ((hn.pull hf).eval _)
    p.low p.limit)

end RangeMode.AG
