module

public import Fast.CMarkCost

@[expose] public section
namespace Fast.Cascade
open Mat

open Letters

set_option synthInstance.maxSize 512
variable {F J I R W : Type} [Field F] {l q : ℕ}

/-- Each source uses its own set of slots. In each active block the
two directions use disjoint subsets of their respective letters. -/
structure Separated (d : Label l q → Direction (Slots l q))
    (a : Mat F (Label l q) (Label l q)) where
  s : Label l q → Ortho (Slots l q)
  valid : ∀ w v, a w v ≠ 0 → s w = s v ∧
    (∀ k, marks Finset.univ v k = false → ((d v).roll (s v)).x k = 0) ∧
    (∀ k, marks Finset.univ v k = true → ((d w).roll (s w)).x k = 0) ∧
    (∀ k, marks Finset.univ w k = false → ((d w).roll (s w)).x k = 0)

variable [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  {d : Label l q → Direction (Slots l q)} {a : Mat F (Label l q) (Label l q)}

def flipAll (F I V J D : Type) [Field F] [Fintype I] [DecidableEq I]
    [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype D] :=
  idm F V ⊠ allAux F I J D

namespace Separated

theorem sparse (g : Separated d a) (b : J → F) :
    localizes (cell (mid I d g.s a b)) := by
  intro w v i k hv hw
  have e : cell (mid I d g.s a b) w v =
      blend (fun j => b j * a w v)
        (core F I ((d v).roll (g.s v)) ((d w).roll (g.s w))) := rfl
  rw [e]
  by_cases h : a w v = 0
  · funext i j
    simp [h,mul,blend]
  obtain ⟨_,hx,_,hy⟩ := g.valid w v h
  rw [blend_left,blend_right]
  have g1 := hx (some (i,k)) (by simp [marks,hv])
  have g2 := hy (some (i,k)) (by simp [marks,hw])
  simp only [piece,core_comm _ g1 g2]

theorem open_packet (g : Separated d a) (h2 : (2:F) ≠ 0) (b : J → F) :
    let p := fiberPerm (fun v => permAux I J (g.s v))
    re (blocks (fun _ _ => 1) (sandwich Finset.univ (cell (mid I d g.s a b)))) p p =
      full I d a b ⊚ flipAll F I (Label l q) J (Slots l q) := by
  intro p
  apply cell_congr
  intro w v
  have em : cell (mid I d g.s a b) w v =
      blend (fun j => b j * a w v)
        (core F I ((d v).roll (g.s v)) ((d w).roll (g.s w))) := rfl
  have ef : cell (full I d a b) w v =
      blend (fun j => b j * a w v) (block F I (d v).swap (d w).swap) := rfl
  have eb : cell (blocks (fun _ _ => 1)
      (sandwich Finset.univ (cell (mid I d g.s a b)))) w v =
      aux F I J (marks Finset.univ v) ⊚ cell (mid I d g.s a b) w v ⊚
        aux F I J (marks Finset.univ v) := by
    funext i j
    exact one_mul _
  change re (cell (blocks _ _) w v) (permAux I J (g.s v)) (permAux I J (g.s w)) = _
  unfold flipAll
  rw [eb,cell_right,em,ef,blend_left,blend_right,blend_right,blend_re]
  by_cases h : a w v = 0
  · simp only [h,mul_zero,blend_zero]
  obtain ⟨e,hx,hy,_⟩ := g.valid w v h
  rw [e] at hy ⊢
  simp only [transfer_eq h2 _ _ hx hy]

variable [Nonempty J] [Fintype R] [Fintype W] {T : Mat F R W} {p c : ℕ}

theorem flexible (g : Separated d a) (hc : Rate (axisH F I) c) (b : J → F) :
    Flexible T (cell (mid I d g.s a b)) (c+Fintype.card J*Fintype.card (Label l q)+1) := by
  intro t
  have e : blocks t (cell (mid I d g.s a b)) = mid I d g.s (fun w v => t w v*a w v) b := by
    funext x y
    simp only [blocks,cell,mid,packet,blend,Finset.mul_sum]
    exact Fintype.sum_congr _ _ fun _ => by ring
  rw [e]
  exact Encoded.plain (mid_rate hc d g.s _ b)

theorem encode (g : Separated d a) (h2 : (2:F) ≠ 0) (hf : Large F q)
    (hc : Rate (axisH F I) c) (hp : ∀ z : Slots l q → F, Encoded T (wave I z) p)
    (b : J → F) :
    Encoded T (full I d a b ⊚ flipAll F I (Label l q) J (Slots l q))
      (localCost l p (c+Fintype.card J*Fintype.card (Label l q)+1)) := by
  rw [← g.open_packet h2 b]
  have hx := marked_cost h2 hf (g.flexible hc b) (g.sparse b) hp Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hx
  exact hx.take.re _

end Separated

end Fast.Cascade
