module

public import RangeMode.AgPatternCode

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {x y n m t b u s : I → Nat} {v : I → Tape} {w : I → Mem}

theorem Access.cached (p : Access e n v u) (hn : Know e n)
    (ht : ∀ i, steps (n i) (u i)≤t i) (hm : ∀ i, m i≤t i)
    (hz : ∀ i, 2*n i+1+b i≤s i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I}, Refines e g f →
      Access g (fun i => n (f i)) (fun i => v (f i)) (fun _ => 0) →
      Writes g (fun i => m (f i)) (fun i => w (f i)) (fun i => t (f i)) (fun i => b (f i))) :
    Writes e m w t s := by
  refine ((Writes.nat (s:=fun _ => 0) hn p).mono ht).usingTable
    (fun i => by dsimp; have := hz i; omega) hz
    (fun i => Nat.le_trans (steps_ge ..) (ht i)) hm ?_
  intro J g f hf hc
  exact run hf ⟨fun hu hk hi => (hc.pull hu).at hk hi⟩

def bucketF {a : Band.Params} (z : Geometry a) (A : List Nat) (r : Bool) (x y : Nat) :=
  (z.grid.z r).diff (a.common.P A) x y

def bucketRow {a : Band.Params} (z : Geometry a) (A : List Nat) (r : Bool) (x y : Nat) : Mem :=
  fun k => (Sweep.bucket z.grid.D z.bucket (bucketF z A r x y) k : Int)

theorem SurveyGrid.diffKeys (h : SurveyGrid e a A z) (r : Bool)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hj : ∀ i, y i<(a i).G) :
    Access e (fun i => (z i).grid.D)
      (fun i k => bias (a i) (bucketF (z i) (A i) r (x i) (y i) k)) (fun i => (a i).Z) := by
  constructor
  intro J g f k hf hk _
  have p := h.pull hf
  exact p.biased ((p.ordinate r (hy.pull hf) (fun _ => hj _) hk).sub
    (p.ordinate r (hx.pull hf) (fun _ => hi _) hk)) (fun _ => p.diffBound r _ _ _ _)

theorem SurveyGrid.bucketRow (h : SurveyGrid e a A z) (r : Bool)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hj : ∀ i, y i<(a i).G) :
    Writes e (fun i => (z i).grid.D) (fun i => AG.bucketRow (z i) (A i) r (x i) (y i))
      (fun i => edgeWork (a i) 3) (fun i => 8*(a i).W) := by
  have ht i := Nat.le_trans (z i).D_d (edge_d _ 3)
  refine (h.diffKeys r hx hi hy hj).cached (b:=fun i => 5*(a i).W) h.D ?_ ht ?_ ?_
  · intro i
    exact Nat.le_trans (scale_by _ (z i).D_d (Nat.le_of_eq (Nat.pow_one _).symm))
      (edge_mono _ (by decide))
  · intro i
    have := Nat.le_trans (z i).D_d (dW _); have := Wp (a i); omega
  intro J g f hf hv
  have p := h.pull hf
  refine hv.sort p.toScalars p.D (fun _ => Geometry.D_pos _) (fun _ => Geometry.D_N _)
    ?_ ?_ (fun _ => ht _) (b:=fun _ => 0) ?_ ?_
  · intro i j _
    exact Nat.lt_of_le_of_lt (Nat.le_trans
      (bias_ok (p.diffBound r i (x (f i)) (y (f i)) j))
      (by omega : 8*(a (f i)).N≤10*(a (f i)).N)) (tenN _)
  · intro i; exact Nat.mul_le_mul (z _).D_d ((a _).power (by decide))
  · intro i; dsimp
    have := Nat.le_trans (z (f i)).D_d (dW _); have := Wp (a (f i)); omega
  intro K l w hw ho
  refine (Writes.nat (r:=fun i => Sweep.bucket (z (f (w i))).grid.D (z (f (w i))).bucket
    (bucketF (z (f (w i))) (A (f (w i))) r (x (f (w i))) (y (f (w i)))))
    (t:=fun i => (a (f (w i))).Z^2) (p.D.pull hw) ?_).mono
    (fun _ => scale_by _ (z _).D_d (Nat.le_refl _))
  constructor
  intro L q b k hb hk hl
  exact ((ho.pull hb).rank (fun _ _ => h.diffBound r _ _ _ _) hk hl).div
    ((p.bucket.pull (hw.trans hb)).eval _)

end RangeMode.AG
