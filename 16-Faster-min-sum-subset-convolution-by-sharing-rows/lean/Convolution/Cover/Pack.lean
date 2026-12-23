module

public import Convolution.Cover.Profile

@[expose] public section
set_option autoImplicit false

/-!
A mask D specifies the suffix positions. The permutation preserves the
relative order in each part. Reindexing uses a scatter, so no inverse
permutation or inverse lookups are assumed.
-/

namespace MSSC

def extractBits (c : Bool) (D s : Mask) :=
  ((D.zip s).filter (fun a => a.1 == c)).map Prod.snd

def separate (D s : Mask) : Pair := (extractBits false D s,extractBits true D s)

def pack (D s : Mask) := extractBits false D s ++ extractBits true D s

variable {D s t a b : Mask} {m n d k : Nat}

@[simp] theorem extract_f (D s : Mask) (b : Bool) :
    extractBits false (false::D) (b::s) = b::extractBits false D s ∧
    extractBits true (false::D) (b::s) = extractBits true D s := by
  simp [extractBits]

@[simp] theorem extract_t (D s : Mask) (b : Bool) :
    extractBits false (true::D) (b::s) = extractBits false D s ∧
    extractBits true (true::D) (b::s) = b::extractBits true D s := by
  simp [extractBits]

theorem extract_size (h : s.length = D.length) :
    (extractBits false D s).length = D.length-pop D ∧
    (extractBits true D s).length = pop D := by
  induction D generalizing s with
  | nil => simp [extractBits]
  | cons x D ih =>
    cases s with
    | nil => simp at h
    | cons y s =>
      have e := ih (by simpa using h : s.length = D.length)
      have := pop_le D
      cases x <;> simp [e] <;> omega

theorem extract_pop (D s : Mask) :
    pop (extractBits false D s) = pop (diff s D) ∧
    pop (extractBits true D s) = pop (meet s D) := by
  induction D generalizing s with
  | nil => simp [extractBits,diff,meet]
  | cons x D ih =>
    cases s with
    | nil => simp [extractBits,diff,meet]
    | cons y s => cases x <;> cases y <;> simp [ih]

theorem extract_sum (h : s.length = D.length) :
    pop (extractBits false D s) + pop (extractBits true D s) = pop s := by
  induction D generalizing s with
  | nil => simp at h; simp [h,extractBits]
  | cons x D ih =>
    cases s with
    | nil => simp at h
    | cons y s =>
      have e := ih (by simpa using h : s.length = D.length)
      cases x <;> cases y <;> simp <;> omega

theorem separate_inj (hs : s.length = D.length) (ht : t.length = D.length)
    (h : separate D s = separate D t) : s = t := by
  induction D generalizing s t with
  | nil => simp_all
  | cons x D ih =>
    cases s <;> cases t <;> simp only [List.length_cons,List.length_nil] at hs ht
    all_goals try omega
    rename_i y s z t
    have h₁ : s.length = D.length := by omega
    have h₂ : t.length = D.length := by omega
    cases x <;> simp [separate] at h <;> simp only [List.cons.injEq] <;>
      exact ⟨by grind,ih h₁ h₂ (by simp only [separate,Prod.mk.injEq]; grind)⟩

theorem separate_onto (D : Mask) (ha : a.length = D.length-pop D)
    (hb : b.length = pop D) : ∃ s, s.length = D.length ∧ separate D s = (a,b) := by
  induction D generalizing a b with
  | nil => simp at ha hb; exact ⟨[],rfl,by simp [ha,hb,separate,extractBits]⟩
  | cons x D ih =>
    have := pop_le D
    cases x
    · simp only [List.length_cons,pop_f] at ha hb
      cases a with
      | nil => simp at ha; omega
      | cons y a =>
        obtain ⟨s,hs,h⟩ := ih (a := a) (by rw [List.length_cons] at ha; omega) hb
        exact ⟨y::s,by simp [hs],by simp [separate] at h ⊢; exact h⟩
    · simp only [List.length_cons,pop_t,Nat.add_sub_add_right] at ha hb
      cases b with
      | nil => simp at hb
      | cons y b =>
        obtain ⟨s,hs,h⟩ := ih ha (b := b) (by simpa using hb)
        exact ⟨y::s,by simp [hs],by simp [separate] at h ⊢; exact h⟩

theorem pack_len (hs : s.length = D.length) : (pack D s).length = D.length := by
  rw [pack,List.length_append,(extract_size hs).1,(extract_size hs).2,
    Nat.sub_add_cancel (pop_le _)]

theorem pack_inj (hs : s.length = D.length) (ht : t.length = D.length)
    (e : pack D s = pack D t) : s = t := by
  have h (v : Mask) (hv : v.length = D.length) :
      separate D v = ((pack D v).take (D.length-pop D),(pack D v).drop (D.length-pop D)) := by
    unfold separate pack
    rw [← (extract_size hv).1,List.take_left,List.drop_left]
  apply separate_inj hs ht
  rw [h s hs,h t ht,e]

theorem Cut.extract (hc : Cut a b s) (D : Mask) (v : Bool) :
    Cut (extractBits v D a) (extractBits v D b) (extractBits v D s) := by
  induction hc generalizing D with
  | nil => simp [extractBits]; exact .nil
  | outside _ ih | left _ ih | right _ ih =>
    cases D with
    | nil => simp [extractBits]; exact .nil
    | cons x D =>
      cases v <;> cases x <;> simp <;>
        first | exact ih _ | exact .outside (ih _) | exact .left (ih _) | exact .right (ih _)

theorem Cut.pack (hc : Cut a b s) (D : Mask) :
    Cut (MSSC.pack D a) (MSSC.pack D b) (MSSC.pack D s) :=
  (hc.extract D false).append (hc.extract D true)

end MSSC
