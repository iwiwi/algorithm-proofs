module

public import Convolution.Flow.Presence

@[expose] public section
set_option autoImplicit false

namespace MSSC.Flow
open Datum

inductive Labels (b : Nat) : Datum → Prop
  | nil : Labels b .nil
  | node {v l r} : v.width ≤ b → Labels b l → Labels b r → Labels b (.node v l r)

theorem Labels.put {b : Nat} {v t : Datum} (h : Labels b t) (hb : 2 ≤ b) (hv : v.width ≤ b)
    (p : List Bool) : Labels b (Datum.put (signed 0) v p t) := by
  induction p generalizing t with
  | nil =>
    cases h with
    | nil => exact .node hv .nil .nil
    | node _ hl hr => exact .node hv hl hr
  | cons x p ih =>
    have h0 : (signed 0).width ≤ b := hb
    cases x <;> cases h with
    | nil => first | exact .node h0 (ih .nil) .nil | exact .node h0 .nil (ih .nil)
    | node e hl hr => first | exact .node e (ih hl) hr | exact .node e hl (ih hr)

theorem Labels.width {b : Nat} {t : Datum} (h : Labels b t) :
    t.width ≤ nodes t * (b+2) + 1 := by
  induction h with
  | nil => simp [Datum.width,nodes]
  | node _ _ _ hl hr => simp only [Datum.width,nodes,Nat.add_mul,Nat.one_mul]; omega

theorem value_width (p : Datum) : bits p.snd.integer.natAbs ≤ p.width + 1 := by
  have h := (key_width p).2
  cases e : p.snd <;> rw [e] at h <;> simp [bits,integer,width] at * <;> omega

theorem label_bound (l : List Datum) (w : Nat)
    (hw : ∀ z ∈ l, z.width + bits l.length + 1 ≤ w) :
    Labels w (l.foldr (Datum.insert true) nil) := by
  have hm : maxBits l + bits l.length ≤ max w 2 := by
    cases l with
    | nil => exact Nat.le_max_right _ _
    | cons p l =>
      have hv : ∀ z ∈ p::l, bits z.snd.integer.natAbs ≤ w - bits (p::l).length := by
        intro z hz
        have := hw z hz
        have := value_width z
        omega
      have he : ∀ (l : List Datum) (b : Nat), (∀ z ∈ l, bits z.snd.integer.natAbs ≤ b) →
          maxBits l ≤ b := by
        intro xs b h
        induction xs with
        | nil => exact Nat.zero_le _
        | cons x xs ih => exact Nat.max_le.mpr ⟨h x (by simp),
            ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩
      have := he _ _ hv
      have := hw p (by simp)
      omega
  induction l with
  | nil => exact .nil
  | cons p l ih =>
    have he : bits l.length ≤ bits (l.length+1) := bits_mono (Nat.le_succ l.length)
    have hl : maxBits l ≤ maxBits (p::l) := Nat.le_max_right _ _
    rw [List.length_cons] at hw hm
    have ht := ih (fun z hz => by have := hw z (List.mem_cons_of_mem _ hz);omega) (by omega)
    have hb := hw p (by simp)
    have hn : 2 ≤ w := by unfold bits at hb;omega
    have hz := update_bits p l
    rw [List.length_cons] at hz
    rw [List.foldr_cons,Datum.insert]
    apply ht.put hn
    change bits (p.snd.integer +
      (find (signed 0) (p.fst.path []) (l.foldr (Datum.insert true) nil)).integer).natAbs ≤ w
    omega

theorem group_step (t v : Datum) (p : List Bool) :
    (put nil (.cons v (find nil p t)) p t).width ≤ t.width + v.width + 3*p.length + 4 := by
  induction p generalizing t with
  | nil => cases t <;> simp [put,find,label,width,bits,left,right] <;> omega
  | cons x p ih =>
    have hl := ih t.left
    have hr := ih t.right
    have he : (label nil t).width+t.left.width+t.right.width+1 ≤ t.width+3 := by
      cases t <;> simp [label,left,right,width,bits] <;> omega
    cases x <;> simp only [put,width,find,List.length_cons] <;> omega

theorem group_size (l : List Datum) (w : Nat) (hw : ∀ z ∈ l, z.width ≤ w) :
    (l.foldr (Datum.insert false) nil).width ≤ 1 + l.length * (16*w+4) := by
  induction l with
  | nil => simp [width]
  | cons z l ih =>
    have ht := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    have hm := hw z (by simp)
    have ⟨hf,hs⟩ := key_width z
    have he := path_length z.fst []
    rw [List.length_nil] at he
    rw [List.foldr_cons,Datum.insert,List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (group_step ..) (by omega)

end MSSC.Flow
