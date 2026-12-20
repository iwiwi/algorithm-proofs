module

public import Coord.Terminal

/-! # Sorting networks require at least 1.4225 n log₂ n − O(n) gates -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells SplitPricePinning

open Supply

variable {n : Nat}

private theorem combine {a b c d e f g h : Rat}
    (h₁ : a ≤ b+c+d) (h₂ : c ≤ e+1000000000) (h₃ : d ≤ f+g+h) :
    a ≤ b+e+f+g+h+1000000000 := by grind

theorem funded_positive (hn : 0<n) (net : Net n) (hs : Sorts n net) : Funded net := by
  let R := 16*n+1
  have hR : 16*n < R := Nat.lt_succ_self _
  have hr : R ≤ 17*n := by unfold R; omega
  obtain ⟨k,e,r,h⟩ := scan hR net
  have hk : k<R := by have := h.steps; omega
  have hd : ∀ i, (Pieces.ends e).count i ≤ 2 := by
    intro i; have hi := h.deg i; split at hi <;> omega
  obtain ⟨f,hm,hc⟩ := Pieces.paint e hd
  obtain ⟨s,ho⟩ := Orders.any f ⟨k,hk⟩ r
  obtain ⟨l,hl,hh⟩ := h.run f s ho
  have hp : (footprint l).Perm (List.finRange n) := by rw [hl.sites]; exact h.cover
  have ht := hl.safe h.route
  obtain ⟨y,x,he,hi,hy,hv⟩ :=
    extract hh (hp.symm.nodup (List.nodup_finRange _)) (fun a ha => (ht a ha).1)
  refine ⟨10*R,y,x,he,hi,?_⟩
  intro t h₁ h₂ pins
  let d : Change (10*R) := ⟨t,pins,h₁,h₂⟩
  have hu := terminal_limit hn hs hp ht hy d
  have hb := spent_bound f d k e hm hc hr
  have ha := hv d
  change V*n ≤ E d.law (fun ω => (collisions net (x ω) : Rat)) +
    sumFinRat (envelope y d) + (1/50000)*n + 100000000000000*n*d.t +
      1000000000000000000000000*(countPins d.pins:Rat) + 1000000000
  exact combine ha hu hb

theorem funded_zero (net : Net 0) : Funded net := by
  cases net with
  | cons c _ => exact Fin.elim0 c.lo
  | nil =>
    refine ⟨0,fun _ _ => false,fun _ _ => false,fun _ => rfl,fun w => Fin.elim0 w,?_⟩
    intro t ht hv pins
    change (7113/5000:Rat)*0 ≤ 0 + 0 + (1/50000)*0 + 100000000000000*0*t +
      1000000000000000000000000*0 + 1000000000
    grind

theorem funded (net : Net n) (hs : Sorts n net) : Funded net := by
  cases n with
  | zero => exact funded_zero net
  | succ m => exact funded_positive (Nat.succ_pos m) net hs

theorem many_disagreements :
    ∃ n0 : Nat, ∀ n : Nat, n0 ≤ n → ∀ net : Net n, Sorts n net →
      ∃ x : Fin n → Bool, 569 * n ≤ 400 * collisions net x :=
  single_pass_from_runs funded

/-- The constant is uniform over widths, networks and all admissible m.
Taking m to be the integer part of the binary logarithm costs a linear term. -/
theorem lower_bound :
    ∃ C : Nat, ∀ n m : Nat, 2 ^ m ≤ n → ∀ net : Net n, Sorts n net →
      569 * m * n ≤ 400 * net.length + C * n :=
  bound_from_runs funded

end Coordinated
