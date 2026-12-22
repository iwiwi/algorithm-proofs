module

public import RangeMode.AgScreenLabels

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Deep Sweep Probe

theorem radPos (a : Band.Params) : 0<a.screen.rad := Nat.pow_pos (by decide)

theorem modBound (a : Band.Params) (A : List Nat) (x y c : Nat) :
    (a.screen.modulus (a.common.P A) x y c)<a.screen.rad :=
  (mod_range a.screen.ηp _ _ _ _).2

def collisionsAt (a : Band.Params) (A : List Nat) (x y m v z k : Nat) :=
  agreeErr a.screen.η (a.screen.len 0) (a.screen.label (a.common.P A) x m v)
    (a.screen.label (a.common.P A) y m 0) z k

def chooseSalt (a : Band.Params) (A : List Nat) (x y m v : Nat) :=
  seed a.screen.η (a.screen.len 0) a.screen.U (a.screen.label (a.common.P A) x m v)
    (a.screen.label (a.common.P A) y m 0)

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {x y v k c m z : I → Nat}

theorem Scoring.collides (p : Scoring e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<(a i).G) (hm : Know e m)
    (hv : Know e v) (hl : ∀ i, v i<(a i).screen.rad)
    (hz : Know e z) (hs : ∀ i, z i<(a i).screen.seeds) (hk : Know e k) :
    Flag e (fun i => collisionsAt (a i) (A i) (x i) (y i) (m i) (v i) (z i) (k i)) := by
  have h₁ := p.labelAt hx hi hm hv hl hk
  have h₂ := p.labelAt hy hj hm (Know.zero _) (fun _ => radPos _) hk
  have h₃ := p.colorAt hx hi hm hv hl hz hs hk (fun _ => 0)
  have h₄ := p.colorAt hy hj hm (Know.zero _) (fun _ => radPos _) hz hs hk (fun _ => 0)
  apply (((Flag.eq p.room h₁ h₂).neg p.room).and (Flag.eq p.room h₃ h₄)).congr
  intro i; simp [collisionsAt,agreeErr,Screen.color]; rfl

theorem Scoring.salt (p : Scoring e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<(a i).G) (hm : Know e m)
    (hv : Know e v) (hl : ∀ i, v i<(a i).screen.rad) :
    Eval e (fun i => chooseSalt (a i) (A i) (x i) (y i) (m i) (v i))
      (fun i => (a i).d*(a i).Z^5) := by
  have hw : Access e (fun i => (a i).screen.seeds) (fun i z =>
      (a i).screen.U-Deep.weight (a i).screen.U
        (collisionsAt (a i) (A i) (x i) (y i) (m i) (v i) z))
      (fun i => (a i).screen.U) := by
    constructor
    intro J g f j hf hz hs
    have pp := p.pull hf
    apply (pp.keyCount.eval _).sub
    apply Bits.weight _ pp.room pp.keyCount pp.dimWord
    exact ⟨fun hg hk _ => (pp.pull hg).collides (hx.pull (hf.trans hg)) (fun _ => hi _)
      (hy.pull (hf.trans hg)) (fun _ => hj _) (hm.pull (hf.trans hg))
      (hv.pull (hf.trans hg)) (fun _ => hl _) (hz.pull hg) (fun _ => hs _) hk⟩
  apply (hw.argmax p.room p.seeds (fun _ => Nat.pow_pos (by decide))).mono
  intro i
  apply scaledSteps (a i) (j:=4) (k:=0) (Nat.le_of_eq (screen_seeds _)) _ (a i).dp
  simp [screenU]

theorem Scoring.saltChoice (p : Scoring e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hy : Know e y) (hj : ∀ i, y i<(a i).G) (hc : Know e c) (hl : ∀ i, c i≤(a i).N) :
    Eval e (fun i => (a i).screen.salt ((a i).common.P (A i)) 0 (x i) (y i) (c i))
      (fun i => (a i).d*(a i).Z^5) := by
  apply ((p.modChoice hx hi hy hj hc hl).mono (s:=fun i => (a i).d*(a i).Z^5)
    (fun i => Nat.mul_le_mul_left _ ((a i).power (by decide)))).letVal
  intro g hf hm
  exact (p.pull hf).salt (hx.pull hf) (fun _ => hi _) (hy.pull hf) (fun _ => hj _) hm
    ((hc.pull hf).mod hm) (fun i => Nat.lt_trans (Nat.mod_lt _
      (show 0<(a i).screen.modulus ((a i).common.P (A i)) (x i) (y i) (c i) from
        (mod_range (a i).screen.ηp _ _ _ _).1))
      (modBound (a i) (A i) _ _ _))

end RangeMode.AG
