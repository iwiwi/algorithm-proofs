module

public import RangeMode.AgArgmin

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Deep Sweep Ladder

theorem screen_rad (a : Band.Params) : a.screen.rad=a.Z^2 := by
  change 2^(2*a.t)=(2^a.t)^2
  rw [Nat.mul_comm 2,Nat.pow_mul]

theorem screen_seeds (a : Band.Params) : a.screen.seeds=a.Z^4 := by
  change 2^(2*(2*a.t))=(2^a.t)^4
  rw [← Nat.mul_assoc,Nat.mul_comm (2*2),Nat.pow_mul]

theorem start_rad (a : Band.Params) : 2*startMod a.screen.η=a.screen.rad := by
  have h := a.screen.ηp
  unfold Screen.rad startMod
  rw [← Nat.pow_succ',show (a.screen.η-1).succ=a.screen.η by omega]

theorem center_bound (a : Band.Params) {A : List Nat} (h : A.length<a.N)
    (x y : Nat) : a.core.b.center (a.common.P A) x y≤a.N := by
  unfold Frame.center Frame.coarse Frame.quotient
  split
  · exact Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Nat.div_le_self ..)
      (Nat.le_trans (Base.bounded a.common.p A _ _) (Nat.le_of_lt h)))
  exact Nat.zero_le _

theorem scaledSteps (a : Band.Params) {b u v j k : Nat}
    (hu : u≤a.Z^j) (hv : v≤b*a.Z^k) (hb : 0<b) :
    steps u v ≤ b*a.Z^(j+(k+1)) := by
  apply Nat.le_trans (step_le (twoZ a) hu hv (Nat.mul_pos hb (Nat.pow_pos a.zp)))
  rw [Nat.pow_add,Nat.pow_succ]
  exact Nat.le_of_eq (by ac_rfl)

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {x y j k c m z : I → Nat}

theorem Scalars.rad (p : Scalars e a) : Know e (fun i => (a i).screen.rad) :=
  p.pow p.dub (fun i => by have : (a i).screen.η≤(a i).L := twice_t (a i); omega)

theorem Scalars.seeds (p : Scalars e a) : Know e (fun i => (a i).screen.seeds) :=
  p.screenSeeds.know (p.nat (fun i => by rw [screen_seeds]; exact powerN _ (by decide)))

theorem Scalars.modStart (p : Scalars e a) : Know e (fun i => startMod (a i).screen.η) :=
  p.pow (p.dub.sub p.room.one) (fun i => by have : (a i).screen.η≤(a i).L := twice_t (a i); omega)

theorem Scoring.quotBound (p : Scoring e a A) (i : I) (g k : Nat) :
    (a i).core.b.quotient ((a i).common.P (A i)) g k≤(a i).N :=
  Nat.le_trans (Nat.div_le_self ..)
    (Nat.le_trans (Base.bounded (a i).common.p (A i) _ _) (Nat.le_of_lt (link_small (p.link i))))

theorem Scoring.ghost (p : Scoring e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<(a i).G)
    (hc : Know e c) (hl : ∀ i, c i≤(a i).N) (hm : Know e m) (hk : Know e k) :
    Flag e (fun i => spurious ((a i).core.b.quotient ((a i).common.P (A i)) (x i) (k i))
      ((a i).core.b.quotient ((a i).common.P (A i)) (y i) (k i)) (c i) (m i)) := by
  have hu := (p.quot hx hi hk).add hc (p.broad (fun i => by
    have := p.quotBound i (x i) (k i); have := hl i; omega))
  have hv := p.quot hy hj hk
  apply ((Flag.eq p.room (hu.mod hm) (hv.mod hm)).and ((Flag.eq p.room hu hv).neg p.room)).congr
  intro i; simp [spurious]

theorem Scalars.dimWord (p : Scalars e a) :
    Word e (fun i => (a i).core.b.p.D) := p.word (fun _ => d_small _)

theorem Scoring.modChoice (p : Scoring e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<(a i).G)
    (hc : Know e c) (hl : ∀ i, c i≤(a i).N) :
    Eval e (fun i => (a i).screen.modulus ((a i).common.P (A i)) (x i) (y i) (c i))
      (fun i => (a i).d*(a i).Z^3) := by
  unfold Screen.modulus modAt
  apply (stepChoice (t:=fun i => (a i).core.b.p.D) p.room p.modStart
    (fun _ => Nat.pow_pos (by decide)) _ _).mono
  · intro i
    apply scaledSteps (j:=2) (k:=0) _ _ _ (a i).dp
    · rw [←screen_rad,←start_rad]; omega
    simp [frameD]
  · apply p.nat
    intro i; rw [start_rad,screen_rad]; exact powerN _ (by decide)
  intro J g f l hf hm _
  have pp := p.pull hf
  apply Bits.weight _ pp.room pp.keyCount pp.dimWord
  exact ⟨fun hg hk _ => (pp.pull hg).ghost (hx.pull (hf.trans hg)) (fun _ => hi _)
    (hy.pull (hf.trans hg)) (fun _ => hj _) (hc.pull (hf.trans hg)) (fun _ => hl _)
    (hm.pull hg) hk⟩

end RangeMode.AG
