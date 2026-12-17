module

public import Sorting.Layout
public import Sorting.Demand

@[expose] public section

/-!
# Specifications for the four kinds of ordinary stock
-/

namespace Sorting.Layout
noncomputable section
open Finset Jitter

variable (h : Layout)

def Entry (a : Bool) (x : Key) (y : Span) :=
  y.lo = 0 ∧ |y.hi-h.V a x| ≤ h.w
def Whole (a : Bool) (x : Key) (y : Span) :=
  |y.hi-h.V a x| ≤ 5*h.w ∧ |y.lo-h.U a x| ≤ 5*h.w
def Half (a : Bool) (x : Key) (y : Span) :=
  |y.hi-h.W a true x| ≤ 2*h.e ∧ |y.lo-h.U a x| ≤ 20*h.w
def Final (a : Bool) (x : Key) (y : Span) :=
  |y.hi-h.W a true x| ≤ 3*h.e ∧ |y.lo-h.W a false x| ≤ 3*h.e

def Done (a : Bool) (x : Key) (y : Span) :=
  if h.direct then h.Whole a x y ∧ 10*h.w ≤ h.b*h.T/100 else h.Final a x y

def source (a dir : Bool) := if dir then h.Whole a else h.Half a
def result (a dir : Bool) := if dir then h.Half a else h.Final a
def across (dir : Bool) := if dir then h.P else h.L
def batch (u : Finset Key) (a dir : Bool) :=
  frequent u (h.W a dir) (h.W a (!dir)) h.L h.groups (h.across dir)
def wants (u : Finset Key) (a dir : Bool) :=
  request u (h.W a dir) (h.W a (!dir)) h.L h.groups (h.across dir)

variable {h} {a dir : Bool} {u : Finset Key} {x k : Key} {y z : Span} {v ν : ℝ}

theorem Entry.bounds (hy : h.Entry a x y) (hx : x ∈ h.keys) :
    19/100 ≤ y.hi ∧ y.hi ≤ 25/100 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy.2
  constructor <;> linarith only [hl,hu,(h.peak a hx).1,(h.peak a hx).2,h.wlim]

theorem source_geometry (hd : h.direct = false) (hy : h.source a dir x y) (hx : x ∈ h.keys) :
    1/10000 ≤ y.len ∧ |y.mid - h.W a dir x| ≤ 12*h.w := by
  have he := (h.lengths a hx).1
  cases dir
  · change h.Half a x y at hy
    obtain ⟨h₁,h₂⟩ := abs_le.mp hy.1
    obtain ⟨h₃,h₄⟩ := abs_le.mp hy.2
    rw [h.W₂ hd,Span.mid,Span.len,abs_le]
    refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,h.ew,h.wlim,h.wpos,h.WU hd a x,he]
  · change h.Whole a x y at hy
    obtain ⟨h₁,h₂⟩ := abs_le.mp hy.1
    obtain ⟨h₃,h₄⟩ := abs_le.mp hy.2
    rw [h.W₁ hd,Span.mid,Span.len,abs_le]
    refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,h.wlim,h.wpos,h.VU a x,he]

theorem aim_near (hd : h.direct = false) (hy : h.source a dir x y) (hx : x ∈ h.keys) (hu : y.Within 1)
    (hp : 0 < ν) (hn : ν ≤ h.b/1000) :
    |aim ν dir y - h.W a dir x| ≤ 13*h.w := by
  apply (abs_sub_le _ y.mid _).trans
  linarith only [aim_bound hp.le hu.length dir,(source_geometry hd hy hx).2,hn,h.bw hd]

theorem aim_location (hd : h.direct = false) (hy : h.source a dir x y) (hx : x ∈ h.keys) (hu : y.Within 1)
    (hp : 0 < ν) (hn : ν ≤ h.b/1000) :
    1/10 ≤ aim ν dir y ∧ aim ν dir y ≤ 3/10 := by
  obtain ⟨hl,hh⟩ := abs_le.mp (aim_near hd hy hx hu hp hn)
  constructor <;> linarith only [hl,hh,(h.ends a dir hx).1,(h.ends a dir hx).2,h.wlim]

theorem ends_nn (a dir : Bool) (hx : x ∈ h.keys) : 0 ≤ h.W a dir x := by
  linarith only [(h.ends a dir hx).1]

theorem in_batch (hx : x ∈ h.batch u a dir) : x ∈ u := (mem_freq.mp hx).1

theorem around (hkey : h.Active u) (hx : x ∈ u) (hv : h.wants u a dir x v)
    (hp : 0 ≤ v) :
    ∃ k ∈ u, |h.W a dir k - v| ≤ h.e ∧ |h.W a dir k-h.W a dir x| ≤ 6*h.w ∧
      |h.W a (!dir) k-h.W a (!dir) x| ≤ (if dir then h.w else h.e) := by
  obtain ⟨j,hj,h₁,h₂,h₃⟩ := request_key hv
  have hn := hkey.1 hx
  have hj' := hkey.1 hj
  refine ⟨j,hj,tile_close h.lp (ends_nn _ _ hj') hp h₃,
    (tile_close h.groups_pos (ends_nn _ _ hj') (ends_nn _ _ hn) h₁).trans h.groups_width,?_⟩
  cases dir
  · exact tile_close h.lp (ends_nn _ _ hj') (ends_nn _ _ hn) h₂
  · exact tile_close h.pp (ends_nn _ _ hj') (ends_nn _ _ hn) h₂

theorem advance (hd : h.direct = false) (hkey : h.Active u) (hx : x ∈ u) (hv : h.wants u a dir x v)
    (hp : 0 ≤ v) (hs : ν/10000000 ≤ h.e) :
    ∃ k ∈ u, ∀ y z, h.source a dir x y → Selected ν v dir y z → h.result a dir k z := by
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := around hkey hx hv hp
  refine ⟨k,hk,?_⟩
  intro y z hy hz
  cases dir
  · change h.Half a x y at hy
    change h.Final a k z
    change z.hi = y.hi ∧ |z.lo-v| ≤ _ at hz
    change |h.W a true k-h.W a true x| ≤ h.e at h₃
    rw [Final,hz.1]
    constructor
    · exact (abs_sub_le _ (h.W a true x) _).trans (by
        rw [abs_sub_comm (h.W a true x)];linarith only [hy.1,h₃])
    · exact (abs_sub_le _ v _).trans (by
        rw [abs_sub_comm v];linarith only [hz.2,h₁,hs,h.epos])
  · change h.Whole a x y at hy
    change h.Half a k z
    change z.lo = y.lo ∧ |z.hi-v| ≤ _ at hz
    change |h.W a false k-h.W a false x| ≤ h.w at h₃
    rw [Half,hz.1]
    constructor
    · exact (abs_sub_le _ v _).trans (by
        rw [abs_sub_comm v];linarith only [hz.2,h₁,hs])
    · obtain ⟨hl,hu⟩ := abs_le.mp hy.2
      rw [abs_le] at h₂ h₃ ⊢
      constructor <;> linarith only [hl,hu,h₂.1,h₂.2,h₃.1,h₃.2,h.U_eq hd a k,h.U_eq hd a x,h.wpos]

end
end Sorting.Layout
