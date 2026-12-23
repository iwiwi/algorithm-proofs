module

public import Convolution.Flow.Domain

@[expose] public section
set_option autoImplicit false

/-! A valid request always specifies the right prefix rank. Discard
right prefixes and suffixes of other ranks before taking their product. -/

namespace MSSC

theorem right_subsum (D : Mask) (f : Pair → Int) (h : ∀ p, 0 ≤ f p) :
    total (allRight D) f ≤ total (rows D.length) f := by
  induction D generalizing f with
  | nil => simp [allRight,cube,draws,splits,rowRight,rows_zero,diff]
  | cons x D ih =>
    rw [List.length_cons,total_rows_succ]
    cases x
    · rw [right_f]
      refine Int.le_trans (ih _ (fun _ => Int.add_nonneg (h _) (h _))) (total_le ?_)
      intro a _
      have := h (color true false a)
      omega
    · rw [right_t]
      refine Int.le_trans (ih _ (fun _ => Int.add_nonneg (h _)
        (Int.add_nonneg (h _) (h _)))) (total_le ?_)
      intros; omega

theorem retained_right (D : Mask) (j : Nat) :
    ((allRight D).filter (broad j)).length ≤ (useful D.length j).length := by
  have he := right_subsum D (fun a => if broad j a then 1 else 0) (by intro; split <;> decide)
  have hm (l : List Pair) : ((l.filter (broad j)).length : Int) =
      total l (fun a => if broad j a then 1 else 0) := by
    rw [← Int.mul_one (((l.filter (broad j)).length : Int)),← total_const,total_filter]
  exact Int.ofNat_le.mp (by rw [useful,hm,hm];exact he)

theorem right_le (D : Mask) : rightMass D ≤ 3^D.length := by
  have h := Nat.mul_le_mul_right (3^pop D) (Nat.pow_le_pow_left (by decide : 2 ≤ 3)
    (D.length-pop D))
  rw [← Nat.pow_add,Nat.sub_add_cancel (pop_le D)] at h
  exact h

theorem cross_filter_right {A B : Type} (l : List A) (r : List B) (f : B → Bool) :
    cross l (r.filter f) = (cross l r).filter (fun z => f z.2) := by
  simp [cross,List.filter_flatMap,List.filter_map,Function.comp_def]

namespace Probe
variable {j : Probe} {D : Mask}

def thin (j : Probe) (D : Mask) :=
  cross ((allRight D).filter (broad j.j)) (layer j.d (j.k-j.l))

def bucket (j : Probe) (D : Mask) := bins (j.thin D) (j.offer D)

def pickups (j : Probe) (D : Mask) (a u : Pair) :=
  j.bucket D (j.request D (a,u))

theorem thin_eq (j : Probe) (D : Mask) (a u : Pair) (hu : u ∈ chosen j.d j.k j.l) :
    j.bucket D (j.request D (a,u)) = bins (j.sides D).2 (j.offer D) (j.request D (a,u)) := by
  have hv : pop u.2 = j.k-j.l := by
    obtain ⟨hl,hc⟩ := mem_parts.mp (chosen_parts hu)
    have := (mem_layer.mp hl).2
    have := hc.ranks
    have := of_decide_eq_true (List.mem_filter.mp hu).2
    omega
  rw [bucket,thin,cross_filter,layer,cross_filter_right,sides,bins_eq,bins_eq,
    List.filter_filter,List.filter_filter]
  apply List.filter_congr
  intro b _
  by_cases h : j.offer D b = j.request D (a,u)
  · have g : broad j.j b.1 = true := congrArg (fun t : Ticket => t.2.2.1) h
    have e : b.2 = u.2 := congrArg (fun t : Ticket => t.2.1) h
    simp [g,e,h,hv]
  · simp [h]

theorem thin_le (j : Probe) (D : Mask) : (j.thin D).length ≤ rightMass D * 2^j.d := by
  rw [thin,length_cross,← right_count]
  exact Nat.mul_le_mul (List.length_filter_le ..) (layer_le ..)

theorem thin_bound {t : SplitPlan} (hd : D.length = t.m) (hb : j.j = t.B)
    (hs : j.d = t.d) (hy : j.k-j.l = t.y) : (j.thin D).length ≤ t.room := by
  rw [thin,length_cross,hb,hs,hy]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (retained_right ..))
  rw [useful_card,hd]
  exact t.offerRoom

theorem pickups_le (j : Probe) (D : Mask) (a u : Pair) :
    (j.pickups D a u).length ≤ (j.thin D).length := by
  rw [pickups,bucket,bins_eq]
  exact List.length_filter_le ..

end Probe
end MSSC
