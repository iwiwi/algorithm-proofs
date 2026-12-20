module

public import DynamicLIS.SquareMap
public import DynamicLIS.MachineSearch

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square
open Machine Measured

variable {K : Type} {x y z v p q e u l r a b : Value K}
  {i j k m n W t d h H : Nat} {self f g c cmp : Code}
  {xs ys zs ws vs : List K} {A B C : K}

variable [LT K] [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [DecidableLT K] [DecidableLE K]

open Rope (levels levels_le levels_step)

variable {P : Cut K}

theorem test_rank (ht : Test W P q cmp t) (hx : Node (mapTable K).schema n xs x)
    (hs : Sorted xs) (hw : 3≤W) (hm : xs.length≤W) :
    Runs W (descend cmp) (descend cmp) (.pair x q) (.nat (rank xs P))
      (levels n*(t+120)) := by
  have hp : 0<W := by omega
  induction hx with
  | empty =>
    have l' : Runs W (descend cmp) lo (.pair (vacant K) q) _ 1 := .left
    exact ((l'.getL.getL.eq Runs.zero hp).test_yes rfl Runs.zero).weaken
      (by rw [show levels 0=1 by decide,Nat.one_mul];omega)
  | tip _ he =>
    obtain ⟨A,rfl,rfl⟩ := he
    have l' : Runs W (descend cmp) lo (.pair (Flat.unit (mapTable K) A) q) _ 1 := .left
    have probe := (Runs.right.pair l'.getL.getR.getR).seq (ht (a:=A))
    have eq : Value.ofBool (K:=K) (P.test A)=.nat (rank [A] P) := by
      rw [rank_cons,rank_nil]
      cases P.test A <;> rfl
    rw [eq] at probe
    exact ((l'.getL.getL.eq Runs.zero hp).test_no (by decide)
      ((l'.getL.getL.eq (Runs.one hp) hp).test_yes rfl probe)).weaken
      (by rw [show levels 1=1 by decide,Nat.one_mul];omega)
  | @fork a b xs ys x y hl hr ratio il ir =>
    obtain ⟨hl',hr',_⟩ := List.pairwise_append.mp hs
    rw [List.length_append] at hm
    have h₁ := ratio.pos
    have h₂ := ratio.flip.pos
    have h₃ := ratio.lo
    have h₄ := ratio.hi
    have hlv := Nat.mul_le_mul_right (t+120) (levels_step (n:=a+b) h₁ (by omega))
    have hrv := Nat.mul_le_mul_right (t+120) (levels_step (n:=a+b) h₂ (by omega))
    rw [Nat.succ_mul] at hlv hrv
    specialize il hl' (by omega)
    specialize ir hr' (by omega)
    obtain ⟨A,he,ha,ht'⟩ := lastFacts hl' (Nat.lt_of_lt_of_le h₁ hl.count)
    let node := box (mapTable K).schema (a+b) (xs++ys) (.pair x y)
    have l' : Runs W (descend cmp) lo (.pair node q) _ 1 := .left
    have r' : Runs W (descend cmp) hi (.pair node q) _ 1 := .right
    have left := l'.getR.getL
    have ask := hl.measure left
    change Runs W _ _ _ ((mapTable K).measure xs) _ at ask
    rw [he] at ask
    have probe := (r'.pair ask).seq (ht (a:=A))
    rw [rank_fork P hs ha ht']
    have t₀ := l'.getL.getL.eq Runs.zero hp
    have t₁ := l'.getL.getL.eq (Runs.one hp) hp
    split
    · rename_i ha'
      rw [ha'] at probe
      have u' := (l'.getR.getR.pair r').call ir
      exact (t₀.test_no (by omega) (t₁.test_no (by omega) (probe.hit
        ((hl.size left).sum u' (by have := rank_le_length ys P;omega))))).weaken (by omega)
    · rename_i ha'
      rw [Bool.eq_false_iff.mpr ha'] at probe
      exact (t₀.test_no (by omega) (t₁.test_no (by omega)
        (probe.miss ((left.pair r').call il)))).weaken (by omega)

theorem count_ok (ht : Test W P q cmp t) (hx : MapRep W xs x)
    (hs : Sorted xs) (hw : 3≤W) :
    Runs W self (count cmp) (.pair x q) (.nat (rank xs P)) (countCost W t) := by
  obtain ⟨⟨n,hn⟩,hm⟩ := hx
  exact (test_rank ht hn hs hw (by omega)).fix.weaken
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (levels_le (by have := hn.count;omega : n≤W))) _)

end DynamicLIS.Square
