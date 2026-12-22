module

public import RangeMode.LadderCut

@[expose] public section

namespace RangeMode.Ladder
open Probe Packed Thin Digits Deep Fringe

structure Hit where
  freq : Nat
  left : Nat
  right : Nat

namespace Span

def seek (p : Span) (m : Mem) (i j : Nat) : Work Hit :=
  let a := i/p.u+1
  let b := j/p.u
  if a < b then
    let h := p.z.capped m a b
    ⟨if h.val = 0 then ⟨0,i,i⟩ else ⟨h.val,p.hi i,p.z.read m a h.val*p.u⟩,
      256+h.time⟩
  else ⟨⟨0,i,i⟩,32⟩

def seekTime (p : Span) := 258+138*(p.z.h+1)

structure Correct (p : Span) (A : List Nat) (i j : Nat) (v : Work Hit) : Prop where
  exact : v.val.freq = min p.z.F (p.inner A i j)
  inside : i ≤ v.val.left ∧ v.val.left ≤ v.val.right ∧ v.val.right ≤ j
  first : 0 < v.val.freq →
    ∃ x, v.val.freq ≤ mass A p.B v.val.left v.val.right x ∧ 0 < p.block A x (v.val.right-1)
  time : v.time ≤ p.seekTime

theorem seek_ok {p : Span} {A : List Nat} {i j : Nat} {m : Mem}
    (hij : i ≤ j) (hj : j < p.Q) (hm : Agrees p.z.lc m (p.z.table A)) :
    p.Correct A i j (p.seek m i j) := by
  let a := i/p.u+1
  let b := j/p.u
  have he : p.z.raw A a b = min p.z.F (p.inner A i j) := p.raw_eq _ _ _
  have hb : b < p.z.q := covers hj
  by_cases hh : a < b
  · have ha := Nat.lt_trans hh hb
    have hx := Path.capped_ok hm ha hb
    have ht := p.z.capped_time m a b
    have hy : 256+(p.z.capped m a b).time ≤ p.seekTime := by unfold seekTime; omega
    unfold seek
    dsimp only
    rw [ite_eq_left hh,hx]
    by_cases hv : p.z.raw A a b = 0
    · rw [ite_eq_left hv]
      exact ⟨hv.symm.trans he,⟨Nat.le_refl _,Nat.le_refl _,hij⟩,by intro h; contradiction,hy⟩
    rw [ite_eq_right hv]
    have hp : 0 < p.z.raw A a b := by omega
    obtain ⟨hk,hu,hl⟩ := Path.first_read_spec hm ha hb hp (Nat.le_refl _)
    obtain ⟨hg,hf⟩ := reaches (p := p) hp hu hl
    exact ⟨he,⟨Nat.le_of_lt (p.up i),Nat.mul_le_mul_right p.u (Nat.le_of_lt hg),
        Nat.le_trans (Nat.mul_le_mul_right p.u hk) (p.low j)⟩,fun _ => hf,hy⟩
  · have hv : p.inner A i j = 0 := blank A p.B (Nat.mul_le_mul_right p.u (show b ≤ a by omega))
    unfold seek
    dsimp only
    rw [ite_eq_right hh]
    exact ⟨by simp [hv],⟨Nat.le_refl _,Nat.le_refl _,hij⟩,by intro h; contradiction,
      by dsimp only [seekTime]; omega⟩

theorem approx {p : Span} {A : List Nat} {i j : Nat} {m : Mem}
    (hij : i ≤ j) (hj : j < p.Q) (hm : Agrees p.z.lc m (p.z.table A))
    (hd : high A p.B i j ≤ p.z.F) :
    let f := (p.seek m i j).val.freq
    f ≤ high A p.B i j ∧ high A p.B i j ≤ f+2*(p.u*p.B) := by
  have he := (seek_ok hij hj hm).exact
  have := p.bound A i j; omega

end Span

end RangeMode.Ladder
