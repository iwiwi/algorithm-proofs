module

public import RangeMode.AgPaneCode

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {r : Bool} {x y j l c q v : I → Nat}

theorem Eval.letTwo {t : I → Nat} (hx : Eval e x t) (hy : Eval e y t)
    (run : ∀ {g : Env I}, Refines e g id → Know g x → Know g y → Eval g v t) :
    Eval e v t := by
  apply hx.letVal
  intro g hf hu
  apply (hy.pull hf).letVal
  intro w hw hv
  exact run (hf.trans hw) (hu.pull hw) hv

theorem IndexedSide.scan (h : IndexedSide e a A z r) (hl : Know e l)
    (hu : ∀ i, l i<(a i).screen.delay) (hx : Know e x) (hi : ∀ i, x i<(a i).G)
    (hc : Know e c) :
    Scans e a (fun i => (a i).bins.span)
      (fun i => ((z i).grid.z r).lookup ((a i).common.P (A i)) (l i) (x i) (c i)) 3 :=
  ⟨fun hf hk _ => (h.pull hf).lookup (hl.pull hf) (fun _ => hu _) (hx.pull hf)
    (fun _ => hi _) (hc.pull hf) hk⟩

theorem IndexedSide.withMask (h : IndexedSide e a A z r)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hj : ∀ i, y i<(a i).G)
    (run : ∀ {g : Env I}, Refines e g id →
      Scans g a (fun i => (a i).bins.span)
        (fun i => (z i).grid.mask ((a i).common.P (A i)) r (x i) (y i)) 3 →
      Eval g v (fun i => edgeWork (a i) 21)) :
    Eval e v (fun i => edgeWork (a i) 21) := by
  apply ((h.phase hx hi hy hj).mono (fun _ => edge_mono _ (by decide))).letVal
  intro g hf hl
  apply (((h.maskCode hx hi hy hj).pull hf).mono (fun _ => edge_mono _ (by decide))).letVal
  intro u hu hc
  have hp := hf.trans hu
  exact run hp ((h.pull hp).scan (hl.pull hu) (fun _ => Geometry.phase_lt ..) (hy.pull hp) hj hc)

theorem SurveyGrid.input (h : SurveyGrid e a A z) (side : Bool)
    {S : I → Deep.Mask} (hw : Scans e a (fun i => (a i).bins.span) S 3)
    (hq : Know e (fun i => paneCode (a i) (A i) side (x i) (y i) (j i)))
    (hi : ∀ i, x i<(a i).G) (hl : ∀ i, y i<(a i).G) :
    BinInput e a S (fun i => if side then (z i).grid.Y ((a i).common.P (A i)) (x i) (y i) (j i)
        else (z i).grid.X ((a i).common.P (A i)) (x i) (y i) (j i)) := by
  refine ⟨h.toScalars,hw,?_⟩
  intro J g f k hf hk _
  exact (Survey.pane (h.toRefs.pull hf) side (hq.pull hf)
    (fun _ => paneCode_lt _ _ _ (hi _) (hl _)) hk).congr
      (fun i => paneCode_eq (z (f i)) _ _ _ _ _ _)

theorem IndexedGrid.seed (h : IndexedGrid e a A z)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) (hy : Know e y) (hl : ∀ i, y i<(a i).G)
    (hj : Know e j) :
    Eval e (fun i => (z i).grid.seed ((a i).common.P (A i)) (x i) (y i) (j i))
      (fun i => edgeWork (a i) 21) := by
  apply ((h.paneCode false hx hi hy hl hj).mono (fun _ => edge_mono _ (by decide))).letTwo
    ((h.paneCode true hx hi hy hl hj).mono (fun _ => edge_mono _ (by decide)))
  intro g hf h₁ h₂
  apply ((h.side true).pull hf).withMask (hy.pull hf) hl (hx.pull hf) hi
  intro u hu h₃
  have hm := hf.trans hu
  apply ((h.side false).pull hm).withMask (hx.pull hm) hi (hy.pull hm) hl
  intro w hw h₄
  have p := h.pull (hm.trans hw)
  exact (p.input false (h₃.pull hw) (h₁.pull (hu.trans hw)) hi hl).choose
    (p.input true h₄ (h₂.pull (hu.trans hw)) hi hl)

end RangeMode.AG
