module

public import Shellsort.Groups

/-!
# The losses at gap 9 and the effect of the extra leading comparison

The condition called Pending records a charge still to come at 47.
It can cease to hold only when the key at 47 is read.
-/

@[expose] public section
namespace Shellsort.Path
open Rank Grid

variable {M : Mark} {x : List Nat} {p t r : Nat}

def Pending (M : Mark) :=
  M 47 = false ∧ 0 < right M 3 ∧ 2 ≤ counts 9 M 2

theorem forced (ha : Paired x) (he : Endpoints x)
    (h : forbidden (state (below x t))) : Pending (below x t) := by
  obtain ⟨h₀,h₁,h₂⟩ := h
  have hc := closed ha t
  rw [((state_ok hc).2 0 (by decide)).1] at h₀
  rw [((state_ok hc).2 3 (by decide)).2] at h₁
  rw [state_count hc (by decide)] at h₂
  refine ⟨?_,h₁,h₂⟩
  have hinit : initial 0 = [0,9,18] := by decide +kernel
  have hno : ¬ key x 0 < t := by
    intro hw
    simp [left,hinit,mass,below,hw] at h₀
  unfold Endpoints at he
  simp only [below,decide_eq_false_iff_not]
  omega

theorem pending_step (hx : Input 48 x) (hp : p < 48) (ht : key x p = t)
    (h₀ : Pending (below x t)) (h₁ : ¬Pending (below x (t+1))) :
    p = 47 := by
  have hu : right (below x t) 3 ≤ right (below x (t+1)) 3 := by
    rw [jump_right hx hp ht (by decide)]
    omega
  have hv : counts 9 (below x t) 2 ≤ counts 9 (below x (t+1)) 2 := by
    apply mass_mono
    intro j _
    simp only [below,decide_eq_true_iff]
    omega
  apply Classical.byContradiction
  intro hn
  refine h₁ ⟨?_,Nat.lt_of_lt_of_le h₀.2.1 hu,Nat.le_trans h₀.2.2 hv⟩
  rw [changes hx hp ht (by decide),h₀.1]
  simp [Ne.symm hn]

theorem last_extra (hx : Input 48 x) (ht : key x 47 = t)
    (h₀ : Pending (below x t)) :
    left (below x (t+1)) 2 - 1 < loss 9 (below x (t+1)) 47 := by
  have hu := (jump_target hx (by decide) ht (by decide)).2
  have hps : positions 48 9 2 = positions 47 9 2 ++ [47] := by decide +kernel
  have hs : counts 9 (below x (t+1)) 2 = counts 9 (below x t) 2 + 1 := by
    have h := mass_add hx (by decide) ht (positions 48 9 2)
      (positions_nodup _ _ (by decide)) (fun _ h => ((mem_positions (by decide : 0<9)
        (by decide : 2<9)).mp h).1)
    rw [ite_eq_left (by decide +kernel : 47 ∈ positions 48 9 2)] at h
    exact h
  have hm : mass (below x (t+1)) [47] = 1 := by simp [mass,below,ht]
  unfold counts at hs
  rw [hps,mass_append,hm] at hs
  have hq : counts 9 (below x t) 2 = left (below x t) 2 + right (below x t) 3 :=
    right_chain _ (by decide)
  rw [hu]
  have h1 := h₀.2.1
  have h2 := h₀.2.2
  change left _ 2 - 1 < mass (below x (t+1)) (positions 47 9 2) - 1
  unfold counts at hq h2
  rw [hps] at hq h2
  omega

theorem loss_target (M : Mark) (hp : p < 48) (hl : 26 ≤ p) :
    left M (p%9) - 1 ≤ loss 9 M p := by
  have whole : ∀ i : Fin 48, 26 ≤ i.val → positions i 9 (i.val%9) =
      initial (i.val%9) ++ (positions i 9 (i.val%9)).drop (initial (i.val%9)).length :=
    by decide +kernel
  have he := whole ⟨p,hp⟩ hl
  dsimp only at he
  rw [left,ite_eq_left (Nat.mod_lt _ (by decide : 0<9)),loss,he,mass_append]
  omega

theorem loss_start (hx : Input 48 x) (ha : Paired x) (hp : p < 26) (ht : key x p = t) :
    localLoss (p%9) (right (below x (t+1)) (p%9)) ≤ loss 9 (below x (t+1)) p := by
  let r := p%9
  unfold localLoss
  split
  next h =>
    obtain ⟨hr,hq,hy⟩ := h
    rw [(jump_start hx hp ht).2] at hy
    have hs : ∀ j : Fin 9, 4 ≤ j.val → j.val ≤ 7 →
        targets j = [j.val+26,j.val+9+26] ∧
        initial j = [j.val,j.val+9,j.val+18] ∧
        positions (j.val+18) 9 j = [j.val,j.val+9] := by decide +kernel
    have hu : r < 9 := Nat.mod_lt _ (by decide)
    obtain ⟨h₁,h₂,h₃⟩ := hs ⟨r,hu⟩ hr hq
    change targets r = [r+26,r+9+26] at h₁
    change initial r = [r,r+9,r+18] at h₂
    change positions (r+18) 9 r = [r,r+9] at h₃
    change 2 ≤ right (below x t) r at hy
    rw [right,ite_eq_left hu,h₁,mass] at hy
    have hm : below x t (r+26) = true ∧ below x t (r+9+26) = true := by
      cases ha' : below x t (r+26) <;> cases hb' : below x t (r+9+26) <;>
        simp [ha',hb'] at hy ⊢
    have hl := closed ha t r (by omega) hm.1
    have hj := closed ha t (r+9) (by omega) hm.2
    simp only [below,decide_eq_true_iff] at hl hj
    have hi : p ∈ initial r := (mem_initial hu).mpr ⟨hp,rfl⟩
    rw [h₂] at hi
    simp at hi
    have he : p = r+18 := by
      rcases hi with he|he|he
      · rw [he] at ht; omega
      · rw [he] at ht; omega
      · exact he
    change 1 ≤ mass (below x (t+1)) (positions p 9 r) - 1
    rw [he,h₃]
    simp [mass,below,show key x r < t+1 by omega,show key x (r+9) < t+1 by omega]
  · exact Nat.zero_le _

end Shellsort.Path
