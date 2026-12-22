module

public import RangeMode.AgScreenChoice

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Deep Sweep

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {x y v k c m z b w : I → Nat}

theorem screenPower (a : Band.Params) : 2*a.screen.η≤a.L := by
  change 2*(2*a.t)≤a.q+a.b
  have := a.ample; omega

theorem radLimit (a : Band.Params) : a.screen.rad≤a.N := by
  rw [screen_rad]; exact powerN _ (by decide)

theorem seedLimit (a : Band.Params) : a.screen.seeds≤a.N := by
  rw [screen_seeds]; exact powerN _ (by decide)

theorem Scoring.labelBound (p : Scoring e a A) (i : I) (x m v k : Nat)
    (hv : v<(a i).screen.rad) :
    (a i).screen.label ((a i).common.P (A i)) x m v k≤2*(a i).N := by
  apply Nat.le_trans (Nat.mod_le ..)
  have hh := Nat.le_trans (Nat.mod_le _ m) (p.quotBound i x k)
  have := radLimit (a i)
  change (a i).core.b.quotient ((a i).common.P (A i)) x k%m+v≤_
  omega

theorem Scoring.labelAt (p : Scoring e a A)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hm : Know e m)
    (hv : Know e v) (hl : ∀ i, v i<(a i).screen.rad) (hk : Know e k) :
    Know e (fun i => (a i).screen.label ((a i).common.P (A i)) (x i) (m i) (v i) (k i)) :=
  (((p.quot hx hi hk).mod hm).add hv (p.broad (fun i => by
    have hh := Nat.le_trans (Nat.mod_le _ (m i)) (p.quotBound i (x i) (k i))
    have := hl i; have := radLimit (a i); omega))).mod hm

theorem Scalars.hashAt (p : Scalars e a) (hb : Know e b) (ht : ∀ i, 2*b i≤(a i).L)
    (hw : Know e w) (hz : Know e z) (hs : ∀ i, z i≤(a i).N)
    (hx : Know e x) (hl : ∀ i, x i≤2*(a i).N) :
    Know e (fun i => Deep.hash (b i) (w i) (z i) (x i)) := by
  have h₂ := p.room.two.mul hb (p.logWord ht)
  have hn := h₂.pow (p.nat (fun i => Nat.pow_le_pow_right (by decide) (ht i)))
  have hr := p.pow (h₂.sub hw) (fun i => by have := ht i; omega)
  have hu := hz.mul hx (p.boundN (by decide : 3≤19) (fun i => by
    rw [Nat.pow_succ',Nat.pow_two]
    exact Nat.mul_le_mul (hs i) (Nat.le_trans (hl i) (Nat.mul_le_mul_right _ (NN _)))))
  exact (hu.mod hn).div hr

theorem Scalars.colorLen (p : Scalars e a) (j : I → Nat) :
    Know e (fun i => (a i).screen.len (j i)) :=
  (p.lit 4 (by decide)).mul p.r (p.logWord (fun i => by
    change 4*(a i).r≤_
    have := (a i).slack; have := twice_t (a i); omega))

theorem Scoring.colorAt (p : Scoring e a A)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hm : Know e m)
    (hv : Know e v) (hl : ∀ i, v i<(a i).screen.rad)
    (hz : Know e z) (hs : ∀ i, z i<(a i).screen.seeds)
    (hk : Know e k) (j : I → Nat) :
    Know e (fun i => (a i).screen.color ((a i).common.P (A i)) (j i) (x i)
      (m i) (v i) (z i) (k i)) :=
  p.hashAt p.dub (fun _ => screenPower _) (p.colorLen j) hz
    (fun i => Nat.le_trans (Nat.le_of_lt (hs i)) (seedLimit _))
    (p.labelAt hx hi hm hv hl hk) (fun i => p.labelBound _ _ _ _ _ (hl i))

end RangeMode.AG
