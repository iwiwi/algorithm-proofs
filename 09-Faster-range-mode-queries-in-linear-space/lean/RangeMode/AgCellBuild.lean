module

public import RangeMode.AgRequestOffset

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

variable {I : Type} {e : Env I} {a : I → Band.Params}
  {n m s t b u : I → Nat} {w : I → Mem} {xs : I → List Nat}

theorem Writes.byCell (hn : Know e n) (ht : ∀ i, 0<t i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Writes g (fun _ => 1) (fun i _ => w (f i) (j i)) (fun i => t (f i)) (fun i => s (f i))) :
    Prints e n w t s := by
  apply ((Writes.times (m:=fun _ => 1) (w:=fun i j _ => w i j)
    hn ht run).resize (fun i => Nat.mul_one _)).congr
  intro i j _; simp [Thin.pack]

theorem cacheList (hx : Know e (fun i => (xs i).length))
    (hc : Access e (fun i => (xs i).length) (fun i => nth (xs i)) u)
    (ht : ∀ i, steps (xs i).length (u i)≤t i) (hm : ∀ i, m i≤t i)
    (hz : ∀ i, 2*(xs i).length+1+b i≤s i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I}, Refines e g f →
      RandomList g (fun i => xs (f i)) →
      Writes g (fun i => m (f i)) (fun i => w (f i)) (fun i => t (f i)) (fun i => b (f i))) :
    Writes e m w t s :=
  hc.cached hx ht hm hz (fun hf hv => run hf ⟨hx.pull hf,hv⟩)

theorem Zpower_pos (a : Band.Params) (k : Nat) : 0<a.Z^k := Nat.pow_pos a.zp

theorem Zpower_le (a : Band.Params) {j k n u : Nat} (hn : n≤a.Z^j) (ht : u≤a.Z^k) :
    n*u≤a.Z^(j+k) := Nat.le_trans (Nat.mul_le_mul hn ht) (Nat.le_of_eq (Nat.pow_add ..).symm)

end RangeMode.AG
