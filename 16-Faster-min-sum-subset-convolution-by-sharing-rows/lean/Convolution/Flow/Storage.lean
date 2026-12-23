module

public import Convolution.Flow.Labels

@[expose] public section
set_option autoImplicit false

/-! A bound on copying the entire live dictionary at every boundary,
including when all records use a single key. It allows reclamation
of superseded paths without retaining any producer workspace. -/

namespace MSSC.Flow
open Datum

theorem copy_value (x v : Datum) : Allocate x v (2*v.width) := by
  induction v with
  | nil => exact (.reuse .nil : Allocate x _ _).pad (Nat.zero_le _)
  | flag f => exact (Allocate.flag f).pad (by decide +revert)
  | num n => exact (Allocate.num n).pad (by simp [width,bits]; omega)
  | signed i => exact (Allocate.signed i).pad (by simp [width,bits]; omega)
  | pair _ _ h g => exact (h.pair g).pad (by simp [width]; omega)
  | cons _ _ h g => exact (h.cons g).pad (by simp [width]; omega)
  | node _ _ _ h g e => exact (h.node g e).pad (by simp [width]; omega)

theorem sq (w : Nat) : (w+1)^2 = w*w + 2*w + 1 := by
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add w,Nat.mul_one,Nat.one_mul]
  omega

theorem live_width {l : List Datum} {w r} {a : Bool} (h : Slots a l r)
    (hw : ∀ z ∈ l, z.width + bits l.length + 1 ≤ w) :
    (l.foldr (Datum.insert a) nil).width ≤ 1 + r * (8*(w+1)^2) := by
  have hs : ∀ z ∈ l, z.width ≤ w := by intro z hz;have := hw z hz;omega
  cases a
  · exact Nat.le_trans (group_size l w hs)
      (Nat.add_le_add_left (Nat.mul_le_mul (show l.length ≤ r from h) (by rw [sq];omega)) _)
  · obtain ⟨ks,hk,hc⟩ := (show ∃ ks : List Datum, ks.length ≤ r ∧ ∀ z ∈ l, z.fst ∈ ks from h)
    have hn := node_bound l ks w hc hs
    apply Nat.le_trans (label_bound l w hw).width
    rw [Nat.add_comm 1]
    apply Nat.add_le_add_right
    apply Nat.le_trans (Nat.mul_le_mul_right _ hn)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hk (by rw [sq,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_assoc];omega)

theorem retained {l : List Datum} {w r} {a : Bool} (h : Slots a l r)
    (hw : ∀ z ∈ l, z.width + bits l.length + 1 ≤ w)
    {q : List Datum} (hq : q.Sublist l) (x : Datum) :
    Allocate x (Datum.build a q) (16*((r+1)*(w+1)^2)) := by
  have hu : Slots a q r := by
    cases a
    · exact Nat.le_trans hq.length_le (show l.length ≤ r from h)
    · obtain ⟨ks,hk,hc⟩ := (show ∃ ks : List Datum, ks.length ≤ r ∧ ∀ z ∈ l, z.fst ∈ ks from h)
      exact ⟨ks,hk,fun z hz => hc z (hq.subset hz)⟩
  have hv := live_width (w := w) hu (fun z hz => Nat.le_trans
    (Nat.add_le_add_right (Nat.add_le_add_left (bits_mono hq.length_le) _) 1) (hw z (hq.subset hz)))
  have hd : Reach x (if a then signed 0 else nil) := by cases a; exact .nil;exact .zero
  apply (Allocate.pair (.reuse hd) (copy_value x _)).pad
  rw [Nat.succ_mul r ((w+1)^2)]
  rw [Nat.mul_left_comm r] at hv
  have hp : 0 < (w+1)^2 := Nat.pow_pos (by omega)
  omega

end MSSC.Flow
