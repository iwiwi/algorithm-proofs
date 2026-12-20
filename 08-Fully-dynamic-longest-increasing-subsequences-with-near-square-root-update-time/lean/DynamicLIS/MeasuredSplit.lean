module

public import DynamicLIS.MeasuredCut

@[expose] public section

set_option autoImplicit false
namespace DynamicLIS.Measured
open Machine
open Rope (Ratio levels)
variable {K T : Type} [LT K] [DecidableLT K] {M : Schema K T}
  {xs ys : List T} {p q e : Value K} {a b i j W t u v : Nat}
  {self f g c mix : Code}

variable {cut : Code}

theorem Mixer.cutStep (m : Mixer M W mix u) (s : Cutter M W cut v)
    (hx : Node M a xs p) (hv : M.valid xs) (hw : 3*xs.length≤W)
    {d : Nat} (hd : levels a ≤ d) :
    Cuts M W (Measured.cutStep mix cut) (Measured.cutStep mix cut) (.pair p (.nat i))
      (xs.take i) (xs.drop i) (d*(joinCost W u+180)+v) := by
  induction d generalizing a xs p i with
  | zero => unfold levels at hd; omega
  | succ d ih =>
    rw [Nat.succ_mul]
    let body := Measured.cutStep mix cut
    have hl : Runs W body lo (.pair p (.nat i)) p 1 := .left
    have hr : Runs W body hi (.pair p (.nat i)) (.nat i) 1 := .right
    have hp := m.big
    by_cases h₀ : i=0
    · subst i
      rw [List.take_zero,List.drop_zero]
      exact ⟨_,_,(hr.no rfl (empty_ok.pair hl)).weaken (by omega),
        ⟨_,.empty⟩,⟨_,hx⟩⟩
    have hf := hr.lt (hx.size hl) (by omega)
    by_cases hi' : i<xs.length
    case neg =>
      rw [decide_eq_false hi'] at hf
      rw [List.take_of_length_le (by omega),List.drop_eq_nil_of_le (by omega)]
      exact ⟨_,_,(hr.yes (test_pos (by omega)) (hf.no rfl (hl.pair empty_ok))).weaken
        (by omega),⟨_,hx⟩,⟨_,.empty⟩⟩
    rw [decide_eq_true hi'] at hf
    have hg := (hx.weight hl).eq (Runs.one (by omega)) (by omega)
    by_cases ha : a=1
    · subst a
      obtain ⟨z,hz,rfl⟩ := hx.one
      have g := s.run (caller := body) hz hv hw (by omega) hi'
      exact (((g.yes hg rfl).yes hf rfl).yes hr (test_pos (by omega))).weaken (by omega)
    rw [decide_eq_false ha] at hg
    have := hx.positive (by omega)
    obtain ⟨l,r,us,vs,z,w,h₁,h₂,⟨hlp,hlr,hrl⟩,rfl,rfl,rfl⟩ := hx.children (by omega)
    have hn := hr.le (h₁.size hl.getR.getL) (by omega)
    have hw' := hw
    rw [List.length_append] at hw'
    by_cases ht : i≤us.length
    · rw [decide_eq_true ht] at hn
      have hd' := Rope.levels_step (m := l) (n := l+r) hlp (by omega)
      have g := m.goLeft (a := l) h₂ hv hw ht
        (ih h₁ (M.pre hv) (by omega) (by omega))
      exact ((((g.yes hn rfl).no hg rfl).yes hf rfl).yes hr
        (test_pos (by omega))).weaken (by omega)
    · rw [decide_eq_false ht] at hn
      have hd' := Rope.levels_step (m := r) (n := l+r) (by omega) (by omega)
      have g := m.goRight (b := r) h₁ hv hw (by omega : us.length≤i) (Nat.le_of_lt hi')
        (ih h₂ (M.post hv) (by omega) (by omega))
      exact ((((g.no hn rfl).no hg rfl).yes hf rfl).yes hr
        (test_pos (by omega))).weaken (by omega)

def splitCost (W u v : Nat) := 3*logFactor W*(joinCost W u+180)+v+1

theorem Mixer.split (m : Mixer M W mix u) (s : Cutter M W cut v) (hx : Stores M xs p)
    (hv : M.valid xs) (hw : 3*xs.length≤W) :
    Cuts M W self (Measured.splitAt mix cut) (.pair p (.nat i)) (xs.take i) (xs.drop i)
      (splitCost W u v) := by
  obtain ⟨a,hn⟩ := hx
  have hd := Rope.levels_le (n := a) (M := W) (by have := hn.count; omega)
  obtain ⟨l,r,h,h₁,h₂⟩ := m.cutStep (i := i) s hn hv hw hd
  exact ⟨l,r,h.fix,h₁,h₂⟩

theorem Mixer.split_run {h : Heap K} {r : Ref K} (m : Mixer M W mix u)
    (s : Cutter M W cut v) (hx : Stores M xs p) (hv : M.valid xs) (hw : 3*xs.length≤W)
    (hp : At h r (.pair p (.nat i))) :
    let reg : State K := ⟨h,[],.run self (Measured.splitAt mix cut) r⟩
    let time := splitCost W u v
    (∃ g q l z, Machine.advance reg time = ⟨g,[],.ret q⟩ ∧ Keeps h g ∧ At g q (.pair l z) ∧
        Stores M (xs.take i) l ∧ Stores M (xs.drop i) z) ∧
    ∀ j, j≤time → (Machine.advance reg j).space ≤ 2*h.used+6+5*time ∧
      (Machine.advance reg j).mem.used ≤ h.used+time := by
  obtain ⟨l,z,hf,h₁,h₂⟩ := m.split (self := self) (i := i) s hx hv hw
  obtain ⟨⟨g,q,he,hg,hq⟩,hs⟩ := hf.run hp
  exact ⟨⟨g,q,l,z,he,hg,hq,h₁,h₂⟩,hs⟩

end DynamicLIS.Measured
