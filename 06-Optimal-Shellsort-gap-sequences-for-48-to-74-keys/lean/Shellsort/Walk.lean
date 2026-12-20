module

public import Shellsort.Losses

/-!
# Each input follows a certified path

The induction maintains twice the total for the ranks already read, with
all 105 chain indices of gap 9 credited in advance. Losses are charged as
the ranks arrive. A strict inequality saves a comparison at the end.
-/

@[expose] public section
namespace Shellsort.Path

open Rank Grid

variable {F : Book} {x : List Nat} {p t : Nat}

def Edge (F : Book) (M N : Mark) (p : Nat) : Prop :=
  let a := adjusted (state N) (score F (state M)) + 2*later (counts 9 N) (p%9)
  let b := score F (state N) + 2*loss 9 N p
  a ≤ b ∧ (Pending M → ¬Pending N → a < b)

theorem start_edge (hf : Certificate F) (hx : Input 48 x) (ha : Paired x)
    (hp : p < 26) (ht : key x p = t) :
    Edge F (below x t) (below x (t+1)) p := by
  let r := p%9
  let M := below x t
  let N := below x (t+1)
  have hr : r < 9 := Nat.mod_lt _ (by decide)
  have hc : Closed N := closed ha _
  obtain ⟨hi,hj⟩ := jump_start hx hp ht
  have le : right M r ≤ left M r := (valid (closed ha t) r hr).1
  have hx' : left N r = left M r + 1 := by simpa [r,N,M] using hi r hr
  have hy' : right N r = right M r := congrFun hj _
  have ht' := state_ok hc
  have hde := ht'.2 r hr
  have hv : Y (state N) r < X (state N) r := by omega
  have hstep : state N - X (state N) r * strideAt r = state M := by
    rw [hde.1,state,state,encode_start hr hi]
    rw [show right N = right M from hj,Nat.add_sub_cancel]
  have he := (hf.edges _ ht'.1 r hr).1 hv
  rw [hstep,hde.2,later_congr (fun _ h => state_count hc h) hr] at he
  have hl : localLoss r (right N r) ≤ loss 9 N p := loss_start hx ha hp ht
  refine ⟨Nat.le_trans he (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _),?_⟩
  intro h₁ h₂
  have := pending_step hx (by omega) ht h₁ h₂
  omega

theorem target_edge (hf : Certificate F) (hx : Input 48 x) (ha : Paired x)
    (hp : p < 48) (ht : key x p = t) (hl : 26 ≤ p) :
    Edge F (below x t) (below x (t+1)) p := by
  let r := (p-26)%9
  let M := below x t
  let N := below x (t+1)
  have hr : r < 9 := Nat.mod_lt _ (by decide)
  have hu : (r+8)%9 = p%9 := by unfold r; omega
  have hc : Closed N := closed ha _
  obtain ⟨hi,hj⟩ := jump_target hx hp ht hl
  have hy' : right N r = right M r + 1 := by simpa [r,N,M] using hi r hr
  have ht' := state_ok hc
  have hde := ht'.2 r hr
  have hv : 0 < Y (state N) r := by omega
  have hstep : state N - 1 * strideAt r = state M := by
    rw [state,state,encode_target hr hi]
    rw [show left N = left M from hj,Nat.add_sub_cancel]
  have he := (hf.edges _ ht'.1 r hr).2 hv
  have hu' : p%9 < 9 := Nat.mod_lt _ (by decide)
  rw [hstep,hu,(ht'.2 (p%9) hu').1,later_congr (fun _ h => state_count hc h) hu'] at he
  have hl' := loss_target N hp hl
  refine ⟨Nat.le_trans he (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl') _),?_⟩
  intro h₁ h₂
  have : left N (p%9) - 1 < loss 9 N p := by
    obtain rfl := pending_step hx hp ht h₁ h₂
    exact last_extra hx ht h₁
  exact Nat.lt_of_le_of_lt he (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left this (by decide)) _)

def Credit (F : Book) (x : List Nat) (t : Nat) :=
  let a := 2 * (127 + tailPaid x t)
  let b := score F (state (below x t)) + 2 * lost x 9 t
  a ≤ b ∧ (Endpoints x → ¬Pending (below x t) → a < b)

theorem first_state (x : List Nat) : state (below x 0) = 0 := by
  have h : below x 0 = (fun _ => false) := by funext i; simp [below]
  rw [h]
  decide +kernel

theorem final_state (hx : Input 48 x) : state (below x 48) = size - 1 := by
  have h : Agree (below x 48) (fun _ => true) := fun _ hj => decide_eq_true (rank_lt hx hj)
  have he : left (below x 48) = left (fun _ => true) := by
    funext r
    by_cases hr : r < 9
    · simp only [left,hr,↓reduceIte]
      exact mass_congr h _ (fun j hj => Nat.lt_trans ((mem_initial hr).mp hj).1 (by decide))
    · simp [left,hr]
  have hh : right (below x 48) = right (fun _ => true) := by
    funext r
    by_cases hr : r < 9
    · simp only [right,hr,↓reduceIte]
      exact mass_congr h _ (fun _ hj => ((mem_targets hr).mp hj).2.1)
    · simp [right,hr]
  rw [state,he,hh]
  decide +kernel

theorem step_credit (hf : Certificate F) (hx : Input 48 x) (ha : Paired x)
    (hp : p < 48) (ht : key x p = t) (prev : Credit F x t) :
    Credit F x (t+1) := by
  have he : Edge F (below x t) (below x (t+1)) p := by
    by_cases h : p < 26
    · exact start_edge hf hx ha h ht
    · exact target_edge hf hx ha hp ht (Nat.le_of_not_lt h)
  simp only [Edge] at he
  simp only [Credit,tail_add hx hp ht,lost_add hx hp ht] at prev ⊢
  have hl := prev.1
  have hh := he.1
  constructor
  · unfold adjusted at hh
    split at hh <;> omega
  · intro hend hno
    have hn : ¬forbidden (state (below x (t+1))) := fun h => hno (forced ha hend h)
    have hu := he.2
    unfold forbidden at hn
    unfold adjusted at hh hu
    rw [ite_eq_right hn] at hh hu
    by_cases h : Pending (below x t)
    · have := hu h hno
      omega
    · have := prev.2 hend h
      omega

theorem path_credit (hf : Certificate F) (hx : Input 48 x) (ha : Paired x)
    (t : Nat) (hu : t ≤ 48) : Credit F x t := by
  induction t with
  | zero => simp [Credit,tail_zero,lost,first_state,hf.start]
  | succ t ih =>
    obtain ⟨p,hp,ht⟩ := exists_at hx (Nat.lt_of_succ_le hu)
    exact step_credit hf hx ha hp ht (ih (by omega))

theorem last_four (hf : Certificate F) (hx : Input 48 x) (ha : Paired x) :
    22 + cost x [9,7,4,1] ≤ 418 ∧
    (Endpoints x → 22 + cost x [9,7,4,1] < 418) := by
  have he := path_credit hf hx ha 48 (Nat.le_refl _)
  simp only [Credit,final_state hx,hf.finish] at he
  have hp : ¬Pending (below x 48) := by
    intro h
    have := h.1
    simp [below,rank_lt hx (by decide : 47<48)] at this
  have ht := nine_full hx
  rw [←tail_full hx]
  constructor
  · omega
  · intro hend
    have := he.2 hend hp
    omega

end Shellsort.Path
