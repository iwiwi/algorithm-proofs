module

public import RangeMode.AgOrderBuild

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe

def bias (a : Band.Params) (v : Int) : Nat := (v+4*(a.N:Int)).toNat

def narrow (a : Band.Params) (v : Int) := -(4*(a.N:Int))≤v ∧ v≤4*(a.N:Int)

theorem bias_ok {a : Band.Params} {v : Int} (h : narrow a v) : bias a v≤8*a.N := by
  unfold bias; unfold narrow at h; omega

theorem bias_le {a : Band.Params} {v w : Int} (hv : narrow a v) (hw : narrow a w) :
    bias a v≤bias a w ↔ v≤w := by
  unfold bias; unfold narrow at *; omega

theorem N16 (a : Band.Params) : 16≤a.N := Nat.le_trans a.wide (ZN a)

theorem tenN (a : Band.Params) : 10*a.N<a.N^5 := by
  rw [Nat.pow_succ]
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_lt_of_le (by have := N16 a; omega) (Nat.le_self_pow (by decide : 4≠0) a.N))
    (Nat.lt_of_lt_of_le (by decide) (NN a))

theorem GN (a : Band.Params) : a.G≤a.N := Nat.le_trans a.g_le a.QN
theorem dN (a : Band.Params) : a.d≤a.N := Nat.le_trans a.dq a.QN

def gainKey (a : Band.Params) (p : Sweep.Test) (k b : Nat) :=
  if p.x b k then bias a (p.v b k) else 10*a.N

def lossTo (p : Sweep.Test) (k b : Nat) :=
  Deep.weight p.G (fun h => Sweep.takes (fun j => p.x j k) (fun j => p.v j k) h b)

def cumulative (p : Sweep.Test) (j b : Nat) := total j (fun k => lossTo p k b)

theorem cumulative_limit (p : Sweep.Test) (j b : Nat) : cumulative p j b≤j*p.G :=
  total_bound (fun _ _ => weight_length ..)

theorem cumulative_eq (p : Sweep.Test) (b : Nat) : cumulative p p.d b=p.lost b := by
  unfold Sweep.Test.lost Sweep.gain Deep.weight
  rw [total_flip]; rfl

theorem gainKey_loss {a : Band.Params} {p : Sweep.Test} {k b : Nat}
    (hv : ∀ h<p.G, narrow a (p.v h k)) (hb : b<p.G) :
    (if gainKey a p k b<10*a.N then upto p.G (gainKey a p k) (gainKey a p k b)
      else 0)=lossTo p k b := by
  have hl (h) (hh : h<p.G) : bias a (p.v h k)<10*a.N := by
    have := bias_ok (hv h hh); have := NN a; omega
  cases he : p.x b k with
  | false => simp [gainKey,he,lossTo,Deep.weight,Sweep.takes,bit,total_const]
  | true =>
    rw [ite_eq_left (by simpa [gainKey,he] using hl b hb)]
    apply total_congr
    intro h hh
    cases hc : p.x h k with
    | false => simp [gainKey,he,hc,Sweep.takes,Nat.not_le.mpr (hl b hb)]
    | true => simp [gainKey,he,hc,Sweep.takes,bias_le (hv h hh) (hv b hb)]

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {p : I → Sweep.Test} {a : I → Band.Params} {k b : I → Nat}

theorem Scalars.N (s : Scalars e a) : Know e (fun i => (a i).N) :=
  s.pow s.L (by intro i; omega)

theorem Scalars.timesN (s : Scalars e a) (j : Nat) (hj : j≤8191) :
    Know e (fun i => j*(a i).N) :=
  (s.lit j hj).mul s.N (s.broad (fun _ => Nat.mul_le_mul_right _ (by omega)))

structure GainRow (e : Env I) (a : I → Band.Params) (p : I → Sweep.Test) : Prop
    extends Scalars e a where
  widthG : ∀ i, (p i).G=(a i).G
  dsize : Know e (fun i => (p i).d)
  depth : ∀ i, (p i).d≤(a i).d
  eligible : Bits e (fun i => (p i).G) (fun i => (p i).E)
  valid : ∀ i b k, b<(p i).G → k<(p i).d → narrow (a i) ((p i).v b k)
  column : ∀ {J : Type} {g : Env J} {f : J → I} {k b : J → Nat},
    Refines e g f → Know g k → (∀ i, k i<(p (f i)).d) →
    Know g b → (∀ i, b i<(p (f i)).G) →
    Test g (fun i => (p (f i)).x (b i) (k i)) (fun i => (a (f i)).Z^6) ∧
    Eval g (fun i => bias (a (f i)) ((p (f i)).v (b i) (k i))) (fun i => (a (f i)).Z^6)

end RangeMode.AG
