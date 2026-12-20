module

public import DynamicLIS.MeasuredBalance

@[expose] public section

set_option autoImplicit false
namespace DynamicLIS.Measured
open Machine
open Rope (Ratio levels)
variable {K T : Type} [LT K] [DecidableLT K] {M : Schema K T}
  {xs ys : List T} {p q e : Value K} {a b i j W t u v : Nat}
  {self f g c mix : Code}

def joinStep (mix : Code) :=
  Code.branch (heavy lo hi)
    (.thenDo (.pair (lc lo) (.thenDo (.pair (rc lo) hi) .again)) (balance mix))
    (.branch (heavy hi lo)
      (.thenDo (.pair (.thenDo (.pair lo (lc hi)) .again) (rc hi)) (balance mix))
      (link mix))

def join (mix : Code) :=
  Code.branch (wt lo) (.branch (wt hi) (.fix (joinStep mix)) lo) hi

theorem Mixer.joinStep (m : Mixer M W mix u) (ha : Node M a xs p) (hb : Node M b ys q)
    (hp : 0<a) (hq : 0<b) (hv : M.valid (xs++ys)) (hw : 3*(xs++ys).length ≤ W)
    {d : Nat} (hd : levels a + levels b ≤ d) :
    Gives M W (Measured.joinStep mix) (Measured.joinStep mix) (.pair p q)
      (a+b) (xs++ys) (d*(3*u+750)) := by
  induction d generalizing a b xs ys p q with
  | zero => unfold levels at hd; omega
  | succ d ih =>
    rw [Nat.succ_mul]
    let body := Measured.joinStep mix
    have ga : Gives M W body lo (.pair p q) a xs 1 := .of_run .left ha
    have gb : Gives M W body hi (.pair p q) b ys 1 := .of_run .right hb
    have hw' := m.big
    have hb' := hb.count
    have ha' := ha.count
    have hlen := hw
    rw [List.length_append] at hlen
    have t₁ := ga.heavy gb (by omega) (by omega)
    have t₂ := gb.heavy ga (by omega) (by omega)
    by_cases h₁ : 3*b<a
    · obtain ⟨l,r,us,vs,z,w,hl,hr,⟨hlp,hlr,hrl⟩,rfl,rfl,rfl⟩ := ha.children (by omega)
      rw [List.append_assoc] at hv hw ⊢
      rw [Nat.add_assoc]
      have hs := Rope.levels_step (m := r) (n := l+r) (by omega) (by omega)
      obtain ⟨x,hx,hn⟩ := ih hr hb (by omega) hq (M.post hv)
        (by simp only [List.length_append] at hw ⊢; omega) (by omega)
      have left : Runs W body lo (.pair (box M (l+r) (us++vs) (.pair z w)) q) _ 1 :=
        Runs.left
      have entry := (left.getR.getR.pair Runs.right).call hx
      have g := m.balance (self := body) hl hn (by omega) (by omega) hlp
        (by omega) hv hw
      exact ((g.seq (left.getR.getL.pair entry)).yes t₁ h₁).weaken (by omega)
    by_cases h₂ : 3*a<b
    · obtain ⟨l,r,us,vs,z,w,hl,hr,⟨hlp,hlr,hrl⟩,rfl,rfl,rfl⟩ := hb.children (by omega)
      rw [← List.append_assoc] at hv hw ⊢
      rw [← Nat.add_assoc]
      have hs := Rope.levels_step (m := l) (n := l+r) hlp (by omega)
      obtain ⟨x,hx,hn⟩ := ih ha hl hp hlp (M.pre hv)
        (by simp only [List.length_append] at hw ⊢; omega) (by omega)
      have right : Runs W body hi (.pair p (box M (l+r) (us++vs) (.pair z w))) _ 1 :=
        Runs.right
      have entry := (Runs.left.pair right.getR.getL).call hx
      have g := m.balance (self := body) hn hr (by omega) (by omega)
        (by omega) (by omega) hv hw
      exact (((g.seq (entry.pair right.getR.getR)).yes t₂ h₂).no t₁ h₁).weaken (by omega)
    have hr : Ratio a b := ⟨hp,by omega,by omega⟩
    have g := Gives.of_run (m.link (self := body) ha hb hr hv (by omega)) (.fork ha hb hr)
    exact ((g.no t₂ h₂).no t₁ h₁).weaken (by omega)

omit [LT K] [DecidableLT K] in
theorem test_pos (ha : 0<a) : (Value.nat a : Value K).truth=true := by
  simp only [Value.nat,Value.truth,decide_eq_true_eq]; omega

def joinCost (W u : Nat) := 6*logFactor W*(3*u+750)+20

theorem Mixer.join (m : Mixer M W mix u) (ha : Node M a xs p) (hb : Node M b ys q)
    (hv : M.valid (xs++ys)) (hw : 3*(xs++ys).length ≤ W) :
    Gives M W self (Measured.join mix) (.pair p q)
      (a+b) (xs++ys) (joinCost W u) := by
  have hl : Runs W self lo (.pair p q) p 1 := .left
  have hr : Runs W self hi (.pair p q) q 1 := .right
  have ga := ha.weight hl
  have gb := hb.weight hr
  unfold joinCost
  by_cases h₁ : a=0
  · obtain ⟨rfl,rfl⟩ := ha.zero h₁
    subst a
    rw [Nat.zero_add,List.nil_append]
    exact .of_run ((ga.no rfl hr).weaken (by omega)) hb
  by_cases h₂ : b=0
  · obtain ⟨rfl,rfl⟩ := hb.zero h₂
    subst b
    rw [Nat.add_zero,List.append_nil]
    exact .of_run ((ga.yes (test_pos (by omega)) (gb.no rfl hl)).weaken (by omega)) ha
  have hlen := hw
  rw [List.length_append] at hlen
  have h₃ := Rope.levels_le (n := a) (M := W) (by have := ha.count; omega)
  have h₄ := Rope.levels_le (n := b) (M := W) (by have := hb.count; omega)
  obtain ⟨r,hz,hn⟩ := m.joinStep ha hb (by omega) (by omega) hv hw
    (d := 6*logFactor W) (by omega)
  exact .of_run ((ga.yes (test_pos (by omega))
    (gb.yes (test_pos (by omega)) hz.fix)).weaken (by omega)) hn

theorem Mixer.concat (m : Mixer M W mix u) (ha : Stores M xs p) (hb : Stores M ys q)
    (hv : M.valid (xs++ys)) (hw : 3*(xs++ys).length ≤ W) :
    Produces M W self (Measured.join mix) (.pair p q) (xs++ys) (joinCost W u) := by
  obtain ⟨_,hx⟩ := ha
  obtain ⟨_,hy⟩ := hb
  exact ⟨_,m.join hx hy hv hw⟩

end DynamicLIS.Measured
