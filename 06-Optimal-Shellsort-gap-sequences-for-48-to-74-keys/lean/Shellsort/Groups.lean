module

public import Shellsort.Index
public import Shellsort.Lead
public import Shellsort.Later

/-!
# The grouped counts of a threshold set at gap 9

For each i the targets are the translates by 26 of the sources. They
belong to the chain immediately preceding i in cyclic order modulo 9.
-/

@[expose] public section
namespace Shellsort.Path
open Rank Grid

def initial (i : Nat) := positions 26 9 i
def sources (i : Nat) := positions 22 9 i
def targets (i : Nat) := (sources i).map (· + 26)

def left (M : Mark) : Counts := fun i => if i < 9 then mass M (initial i) else 0
def right (M : Mark) : Counts := fun i => if i < 9 then mass M (targets i) else 0
def state (M : Mark) := encode (left M) (right M)

def Closed (M : Mark) := ∀ j < 22, M (j+26) = true → M j = true

variable {M N : Mark} {t r p j : Nat} {x : List Nat}

theorem closed (hx : Paired x) (t : Nat) : Closed (below x t) := by
  intro j hj
  simp only [below,decide_eq_true_iff]
  exact Nat.lt_of_le_of_lt (hx _ hj)

theorem mem_initial (hr : r < 9) :
    p ∈ initial r ↔ p < 26 ∧ p%9 = r := mem_positions (by decide) hr

theorem mem_targets (hr : r < 9) :
    p ∈ targets r ↔ 26 ≤ p ∧ p < 48 ∧ (p-26)%9 = r := by
  simp only [targets,sources,List.mem_map,mem_positions (show 0<9 by decide) hr]
  constructor
  · rintro ⟨a,⟨ha,hr⟩,rfl⟩
    omega
  · rintro ⟨hle,hp,hr⟩
    exact ⟨p-26,⟨by omega,hr⟩,by omega⟩

theorem targets_nodup (r : Nat) : (targets r).Nodup := by
  apply List.pairwise_map.mpr
  exact (positions_nodup 22 r (by decide : 0<9)).imp (fun h => by omega)

theorem target_sum (M : Mark) (r : Nat) :
    mass M (targets r) = mass (fun j => M (j+26)) (sources r) := by
  simp [mass,targets,List.filter_map,Function.comp_def]

theorem local_layout (hr : r < 9) :
    (initial r).length = starts r ∧ (targets r).length = pairs r ∧
    initial r = sources r ++ (initial r).drop (sources r).length ∧
    positions 48 9 r = initial r ++ targets ((r+1)%9) := by
  have all : ∀ i : Fin 9, (initial i).length = starts i ∧ (targets i).length = pairs i ∧
      initial i = sources i ++ (initial i).drop (sources i).length ∧
      positions 48 9 i = initial i ++ targets ((i.val+1)%9) := by decide +kernel
  exact all ⟨r,hr⟩

theorem mass_append (M : Mark) (a b : List Nat) : mass M (a++b) = mass M a + mass M b := by
  simp [mass]

theorem mass_mono (l : List Nat) (h : ∀ j ∈ l, M j = true → N j = true) :
    mass M l ≤ mass N l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (by grind)
    unfold mass at *
    cases h₁ : M a <;> cases h₂ : N a <;> simp [h₁,h₂] at ha ⊢ <;> omega

theorem valid (hm : Closed M) : Admissible (left M) (right M) := by
  intro r hr
  obtain ⟨h₁,h₂,h₃,_⟩ := local_layout hr
  simp only [left,right,hr,↓reduceIte]
  refine ⟨?_,by rw [←h₁]; exact mass_le _ _,by rw [←h₂]; exact mass_le _ _⟩
  rw [target_sum,h₃,mass_append]
  refine Nat.le_trans (mass_mono (sources r) ?_) (Nat.le_add_right _ _)
  intro j hj
  exact hm _ (((mem_positions (n:=22) (by decide) hr).mp hj).1)

theorem state_ok (hm : Closed M) :
    state M < size ∧
    ∀ r < 9, X (state M) r = left M r ∧ Y (state M) r = right M r :=
  encode_ok (valid hm)

theorem right_chain (M : Mark) (hr : r < 9) :
    counts 9 M r = left M r + right M ((r+1)%9) := by
  simp only [counts,(local_layout hr).2.2.2,mass_append,left,right,hr,
    Nat.mod_lt (r+1) (by decide : 0<9),↓reduceIte]

theorem state_count (hm : Closed M) (hr : r < 9) :
    V (state M) r = counts 9 M r := by
  rw [V,(state_ok hm).2 _ hr |>.1, ((state_ok hm).2 _ (Nat.mod_lt _ (by decide))).2]
  exact (right_chain _ hr).symm

theorem jump_left (hx : Input 48 x) (hp : p < 48) (ht : key x p = t) (hr : r < 9) :
    left (below x (t+1)) r = left (below x t) r + if p < 26 ∧ p%9 = r then 1 else 0 := by
  have h := mass_add hx hp ht (initial r) (positions_nodup _ _ (by decide : 0<9))
    (fun j hj => Nat.lt_trans ((mem_initial hr).mp hj).1 (by decide))
  simpa only [left,hr,↓reduceIte,mem_initial hr] using h

theorem jump_right (hx : Input 48 x) (hp : p < 48) (ht : key x p = t) (hr : r < 9) :
    right (below x (t+1)) r = right (below x t) r +
      if 26 ≤ p ∧ (p-26)%9 = r then 1 else 0 := by
  have h := mass_add hx hp ht (targets r) (targets_nodup _)
    (fun j hj => ((mem_targets hr).mp hj).2.1)
  simpa only [right,hr,↓reduceIte,mem_targets hr,hp,true_and] using h

theorem jump_start (hx : Input 48 x) (hp : p < 26) (ht : key x p = t) :
    Increment (left (below x t)) (left (below x (t+1))) (p%9) ∧
    right (below x (t+1)) = right (below x t) := by
  have hu : p < 48 := by omega
  constructor
  · intro r hr
    rw [jump_left hx hu ht hr]
    simp [hp,eq_comm]
  · funext r
    by_cases hr : r < 9
    · rw [jump_right hx hu ht hr]
      simp [Nat.not_le.mpr hp]
    · simp [right,hr]

theorem jump_target (hx : Input 48 x) (hp : p < 48) (ht : key x p = t) (hl : 26 ≤ p) :
    Increment (right (below x t)) (right (below x (t+1))) ((p-26)%9) ∧
    left (below x (t+1)) = left (below x t) := by
  constructor
  · intro r hr
    rw [jump_right hx hp ht hr]
    simp [hl,eq_comm]
  · funext r
    by_cases hr : r < 9
    · rw [jump_left hx hp ht hr]
      simp [Nat.not_lt.mpr hl]
    · simp [left,hr]

end Shellsort.Path
