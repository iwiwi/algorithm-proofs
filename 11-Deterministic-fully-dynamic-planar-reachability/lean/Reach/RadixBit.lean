module
public import Reach.ClockPlaced

@[expose] public section

/-! Extract a bit by repeated division in the charged term language. The number of iterations is itself bounded in the word model. -/
namespace Reach.Radix
open Word Alg Compare
variable {I J X Y : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {x y z m n j k B : Nat} {a b c : I → Nat}

def quot (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => quot x n / 2

theorem quot_le (x n : Nat) : quot x n ≤ x := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [quot]; omega

theorem quot_mono (h : x ≤ y) (n : Nat) : quot x n ≤ quot y n := by
  induction n with
  | zero => exact h
  | succ n ih => rw [quot,quot]; omega

theorem quot_succ (x n : Nat) : quot x (n+1) = quot (x/2) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [quot,ih]; rfl

theorem exhausted (x : Nat) : quot x (halves x).length = 0 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [halves]
    split
    · rename_i h; subst x; rfl
    rw [List.length_cons,quot_succ]
    exact ih _ (by omega)

theorem quick_quot (p : Quick Γ a) (q : Quick Γ b) (t : TinyCost Γ b) :
    Quick Γ (fun i => quot (a i) (b i)) := by
  have r := q.range.fast t
  let val := fun i (l : List Nat) => quot (a i) l.length
  have sm : AccSmall Γ.size (fun i => List.range (b i)) val := by
    obtain ⟨c,k⟩ := p.bound.natOut
    exact ⟨c,fun j => Nat.lt_of_le_of_lt (quot_le ..) (k j.home)⟩
  have v := quick_scan (val:=val) r sm p (by
    intro J Δ π s x l g e w h
    exact (w.div (constant _ 2)).congr (by intro i; simp [val,quot]))
  exact (v.congr (g:=fun i => quot (a i) (b i)) (by intro i; simp [val])).fast
    (t.ofLe (by intro i; simp))

def zeroBit (j x : Nat) := decide (quot x j % 2 = 0)

theorem same_quot (h : quot x (j+1) = quot y (j+1))
    (m : zeroBit j x = zeroBit j y) : quot x j = quot y j := by
  simp [zeroBit,quot] at h m; omega

theorem lt_quot (h : quot x (j+1) = quot y (j+1))
    (m : zeroBit j x = true) (n : zeroBit j y = false) : x < y := by
  simp [zeroBit,quot] at h m n
  exact Nat.lt_of_not_ge fun t => by have := quot_mono t j; omega

end Reach.Radix
