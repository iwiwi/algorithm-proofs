module

public import RangeMode.AgBoundary

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Ladder Packed

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {p : I → Ladder.Path} {x y d : I → Nat}
  {m : I → Mem} {A : I → List Nat}

theorem PathStats.pull (h : PathStats e p) (hf : Refines e g f) :
    PathStats g (fun i => p (f i)) :=
  ⟨h.room.pull hf,h.q.pull hf,h.t.pull hf,h.h.pull hf,h.size.pull hf,h.height.pull hf⟩

theorem PathStats.F (h : PathStats e p) : Know e (fun i => (p i).F) :=
  h.h.pow (h.height.le (fun _ => Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

theorem PathStats.test (h : PathStats e p) (hm : Reader e m)
    (hx : Know e x) (hy : Know e y) (hd : Know e d)
    (ha : ∀ i, Agrees (p i).lc (m i) ((p i).table (A i)))
    (hi : ∀ i, x i < (p i).q) (hj : ∀ i, y i < (p i).q)
    (hp : ∀ i, 0<d i) :
    Flag e (fun i => decide ((p i).raw (A i) (x i) (y i)<d i)) := by
  have hu := h.read hm hx hd
  have hv : Flag e (fun i => decide (y i<min ((p i).read (m i) (x i) (d i)) (top e i))) :=
    Flag.lt h.room hy hu
  apply ((Flag.lt h.room h.F hd).or hv).congr
  intro i
  by_cases hb : (p i).F < d i
  · have hr : (p i).raw (A i) (x i) (y i) < d i := Nat.lt_of_le_of_lt (Nat.min_le_left ..) hb
    simp [hb,hr]
  have hr := Path.low_ok (ha i) (hi i) (hp i) (Nat.le_of_not_gt hb)
  have hh := Path.first_spec (A:=A i) (i:=x i) (hj i) (d i)
  have hl : (p i).first (A i) (x i) (d i) ≤ top e i :=
    Nat.le_trans (threshold_le ..) (Nat.le_sub_one_of_lt (h.size i))
  simp only [hr,Nat.min_eq_left hl,decide_eq_false hb,Bool.false_or]
  exact decide_eq_decide.mpr (by omega)

theorem PathStats.capped (h : PathStats e p) (hm : Reader e m)
    (hx : Know e x) (hy : Know e y)
    (ha : ∀ i, Agrees (p i).lc (m i) ((p i).table (A i)))
    (hi : ∀ i, x i < (p i).q) (hj : ∀ i, y i < (p i).q) :
    Eval e (fun i => ((p i).capped (m i) (x i) (y i)).val)
      (fun i => (p i).h+1) := by
  refine Eval.congr (x:=fun i => (p i).raw (A i) (x i) (y i))
    (binary h.room h.h h.height (fun _ => Nat.min_le_left ..) ?_)
    (fun i => (Path.capped_ok (ha i) (hi i) (hj i)).symm)
  intro J g f d hf hd hp
  exact (h.pull hf).test (hm.pull hf) (hx.pull hf) (hy.pull hf) hd
    (fun _ => ha _) (fun _ => hi _) (fun _ => hj _) hp

end RangeMode.AG
