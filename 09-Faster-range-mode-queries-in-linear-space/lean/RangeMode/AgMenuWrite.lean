module

public import RangeMode.AgSelectList

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Deep Probe

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {x y j k s : I → Nat}

theorem Scalars.keyCount (p : Scalars e a) :
    Know e (fun i => (a i).common.p.d) :=
  p.d.congr (fun i => (a i).eq_d.symm)

theorem Scalars.startCut (p : Scalars e a) (hx : Know e x) (hi : ∀ i, x i≤(a i).G) :
    Know e (fun i => x i*(a i).M) :=
  hx.mul p.M (p.nat (fun i => Nat.le_trans (Nat.mul_le_mul_right _ (hi i))
    (Nat.le_trans (Nat.le_of_eq (a i).GQ) (a i).QN)))

theorem Scalars.succAnchor (p : Scalars e a) (hx : Know e x) (hi : ∀ i, x i<(a i).G) :
    Know e (fun i => x i+1) :=
  hx.add p.room.one (p.nat (fun i => Nat.le_trans (hi i) (Nat.le_trans (a i).g_le (a i).QN)))

theorem Scoring.active (p : Scoring e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hk : Know e k) :
    Flag e (fun i => (a i).core.b.active ((a i).common.P (A i)) (x i) (k i)) :=
  Flag.le p.room ((p.counts hk (p.startCut (p.succAnchor hx hi) hi)).sub
    (p.counts hk (p.startCut hx (fun i => Nat.le_of_lt (hi i))))) p.M

theorem Scoring.rapid (p : Scoring e a A) (hx : Know e x) (hi : ∀ i, x i<(a i).G) :
    Bits e (fun i => (a i).common.p.d)
      (fun i => (a i).common.p.b.rapid ((a i).common.P (A i)) (x i)) :=
  ⟨fun hf hk _ => ((p.pull hf).active (hx.pull hf) (fun _ => hi _) hk).neg (p.room.pull hf)⟩

theorem menu_rate (a : Band.Params) : steps a.G (a.common.p.d+a.B) ≤ near a 5 := by
  rw [steps,a.eq_d,Nat.mul_add,Nat.mul_add,Nat.mul_one,near,Nat.pow_succ,←Nat.mul_assoc,
    ← show near a 4 = a.W*a.Z^4 from rfl]
  have hu := Nat.le_trans (Nat.mul_le_mul a.g_le a.dq) (Qsq a)
  have ht := Nat.le_trans (Nat.mul_le_mul a.g_le a.BQ) (Qsq a)
  have hv := Nat.le_trans (Nat.le_trans a.g_le a.QW) (W_near a 4)
  have hc := Nat.mul_le_mul_left (near a 4) a.wide; omega

theorem Scoring.menus (p : Scoring e a A) :
    Writes e (fun i => (a i).common.menuSize)
      (fun i => (a i).common.p.menus ((a i).common.P (A i)))
      (fun i => near (a i) 5) (fun i => 4*(a i).W) := by
  apply (Writes.grid (m:=fun i => (a i).B) (t:=fun i => (a i).common.p.d+(a i).B)
    (v:=fun i g r => (whereAt (a i).common.p.d
      ((a i).common.p.b.rapid ((a i).common.P (A i)) g) r : Int)) p.G _).mono
      (fun i => menu_rate (a i))
  intro J l h x hf hx hi
  have pp := p.pull hf
  apply ((pp.rapid hx hi).whereAt pp.keyCount pp.B).space
  intro i
  rw [(a (h i)).eq_d]
  have := Nat.le_trans (a (h i)).dq (a (h i)).QW
  have := Wp (a (h i)); omega

end RangeMode.AG
