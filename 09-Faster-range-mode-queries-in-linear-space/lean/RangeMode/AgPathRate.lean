module

public import RangeMode.AgPathWrite

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Cross.Wide Probe

def affordable (t : Band.Params → Tape) :=
  ∃ c : Nat, ∀ i : Subject, ∀ j≤i.a.u, t i.a j*2^j ≤ c*i.simpleTime

variable {t v : Band.Params → Tape}

theorem affordable.add (ht : affordable t) (hv : affordable v) :
    affordable (fun a j => t a j+v a j) := by
  obtain ⟨b,hb⟩ := ht; obtain ⟨c,hc⟩ := hv
  refine ⟨b+c,fun i j h => ?_⟩
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (hb i j h) (hc i j h)

theorem affordable.mono (ht : affordable t)
    (h : ∀ a j, j≤a.u → v a j≤t a j) : affordable v := by
  obtain ⟨c,hc⟩ := ht
  exact ⟨c,fun i j hj => Nat.le_trans (Nat.mul_le_mul_right _ (h i.a j hj)) (hc i j hj)⟩

theorem affordable.sum (ht : affordable t) :
    ∃ c : Nat, ∀ i : Subject, layerCost i.a (t i.a)≤c*i.simpleTime := by
  obtain ⟨c,hc⟩ := ht
  refine ⟨1+2*c,fun i => ?_⟩
  have h₁ := Band.Params.geometric (f:=t i.a) (n:=i.a.u+1) (W:=c*i.simpleTime)
    (fun j hj => hc i j (Nat.le_of_lt_succ hj))
  have h₂ : i.a.u+1≤i.simpleTime := Nat.le_trans i.a.many (Nat.le_trans i.a.tiny
    (Nat.le_trans i.a.zB (Nat.le_trans i.a.BQ (Nat.le_mul_of_pos_left _ i.pos))))
  unfold layerCost
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2]
  exact Nat.add_le_add h₂ h₁

theorem affordable.near {k : Nat} (hk : k<1024) : affordable (fun a _ => AG.near a k) := by
  refine ⟨4,fun i j h => ?_⟩
  have ha := Nat.le_trans (i.a.scale_le h) i.a.tiny
  have hb := Nat.mul_le_mul_left (i.a.Z^k) ha
  rw [← Nat.pow_succ] at hb
  change i.a.W*i.a.Z^k*2^j≤_
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul i.link.space
    (Nat.le_trans hb (Nat.le_trans (i.a.power hk) (Nat.le_trans i.a.strong i.a.BQ))))
    (Nat.le_of_eq (Nat.mul_assoc ..))

theorem affordable.done (ht : affordable t) (h : BuildsLayers t) : Simple (fun _ => True) := by
  obtain ⟨c,hc⟩ := ht.sum
  exact simple_layers h c hc

def courseTime (a : Band.Params) (j : Nat) := pathTime a (a.course j)

theorem freq_rate (a : Band.Params) {j : Nat} (h : j≤a.u) : a.freq j*2^j*a.t≤a.Q := by
  have hu := Nat.mul_le_mul_left (a.freq j)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j≤2*j))
  rw [a.freq_eq h] at hu
  apply Nat.le_trans (Nat.mul_le_mul_right _ hu)
  rw [← a.eqQ]
  have hm := Nat.le_mul_of_pos_left (a.t^2) a.wp
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_right_comm ..)) (Nat.mul_le_mul_left _ hm)

theorem round_mul {x y z t n c : Nat} (h : x*(y*z)≤4*n*(c*t)) :
    y*(x*z)≤4*c*(n*t) := by
  rw [Nat.mul_left_comm]
  exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))

theorem factor_succ {u v t : Nat} (h : u≤v*t) (hp : 0<t) :
    u+1≤(v+1)*t := by
  rw [Nat.succ_mul]; exact Nat.add_le_add h hp

theorem round_rate (clockFactor : Nat) (i : Subject) (hl : i.a.L+1≤clockFactor*i.a.t) {j : Nat} (h : j≤i.a.u) :
    i.a.freq j * roundTime i.a * 2^j ≤ (4*clockFactor)*i.simpleTime := by
  have hf := Nat.le_trans (Nat.mul_le_mul_left (i.a.freq j*2^j) hl)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_left_comm ..))
      (Nat.mul_le_mul_left _ (freq_rate i.a h)))
  have hh := Nat.mul_le_mul (Nat.le_trans i.a.NW i.link.space) hf
  unfold roundTime Subject.simpleTime
  rw [Nat.mul_right_comm]
  exact round_mul hh

theorem course_rate_of (clockFactor : Nat) (ht : ∀ i : Subject, i.a.L+1≤clockFactor*i.a.t) :
    affordable courseTime := by
  refine ⟨4*clockFactor+12,fun i j h => ?_⟩
  have hs : i.a.freq j*fragments (i.a.course j)*2^j=i.a.W := i.a.rows h
  have hg := pieces_pos (course_pos _ h).1
  have hv := Nat.mul_le_mul_right (2^j) (Nat.le_mul_of_pos_right (i.a.freq j) hg)
  rw [hs] at hv
  have hn := Nat.le_trans (Nat.mul_le_mul i.a.NW (i.a.scale_le h))
    (Nat.mul_le_mul i.link.space (Nat.le_trans i.a.tiny (Nat.le_trans i.a.zB i.a.BQ)))
  have hc : i.a.freq j*curveTime i.a (fragments (i.a.course j))*2^j≤4*i.simpleTime := by
    unfold curveTime
    rw [← Nat.mul_assoc,Nat.mul_right_comm _ (i.a.Z^4),hs]
    exact Nat.le_trans (Nat.mul_le_mul i.link.space (Nat.le_trans (i.a.power (by decide : 4≤1024))
      (Nat.le_trans i.a.strong i.a.BQ))) (Nat.le_of_eq (Nat.mul_assoc ..))
  have hn' := Nat.le_trans hn (Nat.le_of_eq (Nat.mul_assoc ..))
  have hw : i.a.W≤4*i.simpleTime := Nat.le_trans i.link.space
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ i.a.qp))
  have hu := round_rate clockFactor i (ht i) h
  change i.a.N*2^j≤4*i.simpleTime at hn'
  change (i.a.N + i.a.freq j*(roundTime i.a +
    curveTime i.a (fragments (i.a.course j))+1))*2^j≤_
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.add_mul,Nat.add_mul,Nat.add_mul,
    Nat.add_mul (4*clockFactor)]
  omega

theorem course_rate : affordable courseTime :=
  course_rate_of (2*factorW Bulk.standard 1+1) (fun i =>
    factor_succ (Nat.le_trans (Nat.le_of_eq i.link.schedule.top) i.link.schedule.t) i.a.tp)

end RangeMode.AG
