module

public import Convolution.Heavy.Serial

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Evaluate one increasing prefix per doubling. If a previous prefix
succeeded, its first success remains the first success forever. -/

namespace MSSC.Heavy

def reach (j : Nat) := 2^j-1

theorem reach_step (j : Nat) : reach (j+1) = 2*reach j+1 := by
  have := Nat.two_pow_pos j
  simp only [reach,Nat.pow_succ]
  omega

theorem reach_all (k : Nat) : k ≤ reach (bits k+1) := by
  have := bits_pow_bound k
  have := Nat.two_pow_pos (bits k)
  simp only [reach,Nat.pow_succ]
  omega

variable {A B I : Type} {l : List B} {j w : Nat} {m : Int} {f : B → Bool} {u : B → Int}

theorem freeze (h : tried l f (reach j) ≠ []) :
    tried l f (reach (j+1)) = tried l f (reach j) := by
  have hr : (l.take (reach (j+1))).take (reach j) = l.take (reach j) := by
    rw [List.take_take,Nat.min_eq_left (by rw [reach_step]; omega)]
  have hs := List.take_append_drop (reach j) (l.take (reach (j+1)))
  rw [hr] at hs
  unfold tried at *
  rw [← hs,List.filter_append]
  cases e : (l.take (reach j)).filter f
  · rw [e] at h; contradiction
  · simp

theorem prefix_cost (h : tried l (pass w l u) (reach j) = []) (m : Int) :
    (l.take (reach (j+1))).length ≤ 4 * losses l u m + 1 := by
  have e : tried l (pass w l u) (min (reach j) l.length) = [] := by
    have hh : l.take (min (reach j) l.length) = l.take (reach j) := by
      rw [← List.take_take,List.take_length]
    simpa only [tried,hh] using h
  have := attempted (Nat.min_le_right _ _) e m
  rw [List.length_take,reach_step]
  omega

variable [Model A] [Model B] {n b t : I → Nat} {x : I → A} {xs : I → List B}

def take (h : Fast n x xs) (ht : Known n x t) (hw : Within n t b) :
    Batch n x (fun i => (xs i).take (t i)) b := by
  let r i := List.range (t i)
  have hr := (Batch.range ht).grow hw
  let z i := (r i).zip (xs i)
  have hx : Batch n x z b :=
    ⟨(hr.code.both (h.work _)).thenDo ((Work.zip _ _).budget
      (hr.count.add ((Poly.const 1).within _))),hr.count.mono fun _ => by rw [List.length_zip]; exact Nat.min_le_left _ _⟩
  apply (hx.map (f:=fun _ => Prod.snd) (Fast.id _).snd.snd).change
  intro i
  apply List.ext_getElem (by simp [z,r])
  intro j _ _
  simp [z,r]

def first (h : Fast n x xs) : Fast n x (fun i => (xs i).take 1) :=
  (take h (.nat x 1) (.refl _ _)).code

end MSSC.Heavy
