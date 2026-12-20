module

public import DynamicLIS.MeasuredGives

@[expose] public section

set_option autoImplicit false
namespace DynamicLIS.Measured
open Machine
open Rope (Ratio levels)
variable {K T : Type} [LT K] [DecidableLT K] {M : Schema K T}
  {xs ys : List T} {p q e : Value K} {a b i j W t u v : Nat}
  {self f g c mix : Code}

def pivotL (mix : Code) :=
  let x := rc lo
  let y := lc lo
  Code.branch (small x y) (combine mix y (combine mix x hi))
    (combine mix (combine mix y (lc x)) (combine mix (rc x) hi))

def pivotR (mix : Code) :=
  let x := lc hi
  let y := rc hi
  Code.branch (small x y) (combine mix (combine mix lo x) y)
    (combine mix (combine mix lo (lc x)) (combine mix (rc x) y))

theorem Mixer.pivotL (m : Mixer M W mix u) (ha : Node M a xs p) (hb : Node M b ys q)
    (h : 3*b<a) (k : 3*a≤13*b) (hp : 0<b)
    (hv : M.valid (xs++ys)) (hw : 3*(xs++ys).length ≤ W) :
    Gives M W self (Measured.pivotL mix) (.pair p q) (a+b) (xs++ys) (3*u+480) := by
  have ga : Gives M W self lo (.pair p q) a xs 1 := .of_run .left ha
  have gb : Gives M W self hi (.pair p q) b ys 1 := .of_run .right hb
  obtain ⟨y,x,vs,us,gy,gx,hr,rfl,rfl⟩ := ga.children (by omega)
  simp only [List.length_append] at hw
  have hy := gy.count
  have hw' := m.big
  have test := gx.small gy (by omega) (by omega)
  unfold Measured.pivotL
  by_cases hs : x<2*y
  · obtain ⟨h₁,h₂⟩ := Rope.single_ratios hp hr h k hs
    rw [List.append_assoc] at hv ⊢
    rw [Nat.add_assoc]
    have g := gx.combine gb m h₁ (M.post hv) (by simp only [List.length_append]; omega)
    have go := gy.combine g m h₂ hv (by simp only [List.length_append]; omega)
    exact (go.yes test hs).weaken (by omega)
  · have := hr.pos
    obtain ⟨l,r,zs,ws,gl,gr,h',rfl,rfl⟩ := gx.children (by omega)
    obtain ⟨h₁,h₂,h₃⟩ := Rope.double_ratios hp hr h k (by omega) h'
    rw [← List.append_assoc vs, List.append_assoc (vs++zs)] at hv ⊢
    rw [← Nat.add_assoc y, Nat.add_assoc (y+l)]
    rw [List.length_append] at hw
    have g₁ := gy.combine gl m h₁ (M.pre hv) (by simp only [List.length_append]; omega)
    have g₂ := gr.combine gb m h₂ (M.post hv) (by simp only [List.length_append]; omega)
    have go := g₁.combine g₂ m h₃ hv (by simp only [List.length_append]; omega)
    exact (go.no test hs).weaken (by omega)

theorem Mixer.pivotR (m : Mixer M W mix u) (ha : Node M a xs p) (hb : Node M b ys q)
    (h : 3*a<b) (k : 3*b≤13*a) (hp : 0<a)
    (hv : M.valid (xs++ys)) (hw : 3*(xs++ys).length ≤ W) :
    Gives M W self (Measured.pivotR mix) (.pair p q) (a+b) (xs++ys) (3*u+480) := by
  have ga : Gives M W self lo (.pair p q) a xs 1 := .of_run .left ha
  have gb : Gives M W self hi (.pair p q) b ys 1 := .of_run .right hb
  obtain ⟨x,y,us,vs,gx,gy,hr,rfl,rfl⟩ := gb.children (by omega)
  simp only [List.length_append] at hw
  have hy := gy.count
  have hw' := m.big
  have test := gx.small gy (by omega) (by omega)
  unfold Measured.pivotR
  by_cases hs : x<2*y
  · obtain ⟨h₁,h₂⟩ := Rope.single_ratios hp hr.flip (by omega) (by omega) hs
    rw [Nat.add_comm x] at h₂
    rw [← List.append_assoc] at hv ⊢
    rw [← Nat.add_assoc]
    have g := ga.combine gx m h₁.flip (M.pre hv) (by simp only [List.length_append]; omega)
    have go := g.combine gy m h₂.flip hv (by simp only [List.length_append]; omega)
    exact (go.yes test hs).weaken (by omega)
  · have := hr.flip.pos
    obtain ⟨l,r,zs,ws,gl,gr,h',rfl,rfl⟩ := gx.children (by omega)
    have hr' := hr.flip
    rw [Nat.add_comm l] at hr'
    obtain ⟨h₁,h₂,h₃⟩ := Rope.double_ratios hp hr' (by omega) (by omega) (by omega) h'.flip
    rw [Nat.add_comm y, Nat.add_comm l] at h₃
    rw [List.append_assoc zs, ← List.append_assoc xs] at hv ⊢
    rw [Nat.add_assoc l, ← Nat.add_assoc a]
    rw [List.length_append] at hw
    have g₁ := ga.combine gl m h₂.flip (M.pre hv) (by simp only [List.length_append]; omega)
    have g₂ := gr.combine gy m h₁.flip (M.post hv) (by simp only [List.length_append]; omega)
    have go := g₁.combine g₂ m h₃.flip hv (by simp only [List.length_append]; omega)
    exact (go.no test hs).weaken (by omega)

def balance (mix : Code) :=
  Code.branch (heavy lo hi) (pivotL mix)
    (.branch (heavy hi lo) (pivotR mix) (link mix))

theorem Mixer.balance (m : Mixer M W mix u) (ha : Node M a xs p) (hb : Node M b ys q)
    (h : 3*a≤13*b) (k : 3*b≤13*a) (hp : 0<a) (hq : 0<b)
    (hv : M.valid (xs++ys)) (hw : 3*(xs++ys).length ≤ W) :
    Gives M W self (Measured.balance mix) (.pair p q) (a+b) (xs++ys) (3*u+580) := by
  have ga : Gives M W self lo (.pair p q) a xs 1 := .of_run .left ha
  have gb : Gives M W self hi (.pair p q) b ys 1 := .of_run .right hb
  have hw' := m.big
  have hb' := hb.count
  have ha' := ha.count
  have hlen := hw
  rw [List.length_append] at hlen
  have t₁ := ga.heavy gb (by omega) (by omega)
  have t₂ := gb.heavy ga (by omega) (by omega)
  by_cases h₁ : 3*b<a
  · exact ((m.pivotL ha hb h₁ h hq hv hw).yes t₁ h₁).weaken (by omega)
  by_cases h₂ : 3*a<b
  · exact (((m.pivotR ha hb h₂ k hp hv hw).yes t₂ h₂).no t₁ h₁).weaken (by omega)
  have hr : Ratio a b := ⟨hp,by omega,by omega⟩
  have g := Gives.of_run (m.link (self := self) ha hb hr hv (by omega)) (.fork ha hb hr)
  exact ((g.no t₂ h₂).no t₁ h₁).weaken (by omega)

end DynamicLIS.Measured
