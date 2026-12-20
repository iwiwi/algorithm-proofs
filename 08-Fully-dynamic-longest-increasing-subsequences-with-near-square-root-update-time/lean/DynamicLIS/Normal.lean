module

public import DynamicLIS.Sweep

@[expose] public section

/-! The second tree stores the maximum with the common first-row
offset taken out. Below that row the offset and the maximum are zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
namespace Jumps
variable {α β : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def offset (t : List α) (y : α) : Option α → Nat
  | none => 0
  | some x => if x ≤ y then rank t (.lt x) else 0

structure Normal (s : Tree α β) (w t k : List α) (c : Counts) : Prop where
  align : Aligned s c
  sub : k ⊆ w
  sorted : Sorted k
  atMax : ∀ y, Maximizes (score t w y) k (offset t y k.head? + atKey s c y)

theorem Normal.empty {s : Tree α β} {c : Counts} (h : Encodes s c []) (w t : List α) :
    Normal s w t [] c := by
  refine ⟨h.align,by simp,.nil,?_⟩
  intro y
  simp [Maximizes,h.eq,offset]

theorem Normal.singleton {s : Tree α β} {c : Counts} {x : α} {w : List α}
    (h : Encodes s c (row w x)) (hx : x ∈ w) (t : List α) :
    Normal s w t [x] c := by
  refine ⟨h.align,by simp [hx],by simp [Sorted],?_⟩
  intro y
  have he : offset t y [x].head? + atKey s c y = score t w y x := by
    simp only [h.eq,List.head?_cons,offset,score]
    split
    · rfl
    · rename_i hn
      have hs : Sorted (row w x) := tails_sorted _
      obtain ⟨u,hu⟩ := row_head hx
      rw [hu] at hs ⊢
      rw [zero_of_before hs ((casesLE x y).resolve_left hn)]
  rw [he]
  exact ⟨by simp,.inr ⟨x,by simp,rfl⟩⟩

theorem first_le {z a : α} {r : List α} (hs : Sorted (z::r)) (ha : a ∈ z::r) : z ≤ a := by
  rcases List.mem_cons.mp ha with rfl|ha
  · exact Std.le_refl _
  · exact Std.le_of_lt ((List.pairwise_cons.mp hs).1 a ha)

theorem Normal.before {s : Tree α β} {w t k : List α} {c : Counts} {z y : α}
    (h : Normal s w t (z::k) c) (hn : ¬z ≤ y) : atKey s c y = 0 := by
  have hm := h.atMax y
  simp only [List.head?_cons,offset,ite_eq_right hn,Nat.zero_add] at hm
  rcases hm.2 with he|⟨a,ha,he⟩
  · exact he
  · rw [← he,score,ite_eq_right (fun hv => hn (Std.le_trans (first_le h.sorted ha) hv))]

theorem Normal.shift {s : Tree α β} {w t u k : List α} {c : Counts}
    (h : Normal s w t k c) (d : Uniform t u k) :
    Normal s w u k c := by
  refine ⟨h.align,h.sub,h.sorted,?_⟩
  intro y
  have hm := h.atMax y
  cases k with
  | nil =>
    simp only [List.head?_nil,offset] at hm ⊢
    exact ⟨by simp,.inl (hm.2.resolve_right (by simp))⟩
  | cons z k =>
    have hz : z ∈ z::k := by simp
    simp only [List.head?_cons,offset] at hm ⊢
    by_cases hzy : z ≤ y
    · rw [ite_eq_left hzy] at hm ⊢
      constructor
      · intro x hx
        have hv := hm.1 _ hx
        have he := d z hz x hx
        by_cases hxy : x ≤ y <;> simp only [score,hxy,↓reduceIte] at hv ⊢ <;> omega
      · have hp := score_pos (h.sub hz) hzy t
        have hl := hm.1 _ hz
        obtain ⟨x,hx,he⟩ := hm.2.resolve_left (by omega)
        have hd := d z hz x hx
        refine .inr ⟨x,hx,?_⟩
        by_cases hxy : x ≤ y <;> simp only [score,hxy,↓reduceIte] at he ⊢ <;> omega
    · rw [ite_eq_right hzy,h.before hzy,Nat.zero_add]
      refine ⟨?_,.inl rfl⟩
      intro x hx
      rw [score,ite_eq_right (fun he => hzy (Std.le_trans (first_le h.sorted hx) he))]
      exact Nat.le_refl _

theorem maximum_rising {w t l r : List α} {x y : α} {a b c d : Nat}
    (hs : Sep l r) (hxy : x ≤ y)
    (ha : Maximizes (score t w x) l a) (hb : Maximizes (score t w x) r b)
    (hc : Maximizes (score t w y) l c) (hd : Maximizes (score t w y) r d)
    (h : a < b) : c < d := by
  obtain ⟨z,hz,hb'⟩ := hb.2.resolve_left (by omega)
  have hzx := active_of_pos (by omega : 0 < score t w x z)
  have hy := hd.1 _ hz
  rcases hc.2 with he|⟨i,hi,he⟩
  · have := score_mono (x := z) hxy t w
    omega
  · have hl := ha.1 _ hi
    have := score_strict (hs i hi z hz) hzx hxy t w (by omega)
    omega

end Jumps
end DynamicLIS
