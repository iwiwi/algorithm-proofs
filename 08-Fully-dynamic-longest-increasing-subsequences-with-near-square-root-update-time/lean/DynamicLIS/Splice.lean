module

public import DynamicLIS.Jumps

@[expose] public section

/-! A persistent maximum for two single-crossing count trees. The gap is
    a difference of scores immediately preceding a recursive interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
namespace Jumps
variable {α β : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

theorem left_edge {l r : Tree α β} {a b c d : Counts} {g : Nat} {z : α} {v : β}
    (p : Pivot z l.keys r.keys) (ha : Aligned l a) (hb : Aligned l b)
    (h : Cross (.fork z l r v) (pair a c) (pair b d) g) {x : α}
    (hx : g + atKey l a x < atKey l b x) : g + mass a < mass b := by
  have := hb.le x
  obtain ⟨u,hu,he⟩ := hb.last (by omega)
  rcases casesLE x u with hxu|hux
  · have huz := p.1 u hu
    have hxz := Std.lt_of_le_of_lt hxu huz
    specialize h hxu
    simp only [at_fork,ite_eq_left hxz,ite_eq_left huz,ha.full he,hb.full he] at h
    exact h hx
  · have ht : ∀ i ∈ l.keys, i ≤ x := fun i hi => Std.le_trans (he _ hi) (Std.le_of_lt hux)
    rwa [ha.full ht,hb.full ht] at hx

theorem cross_left {l r : Tree α β} {a b c d : Counts} {g : Nat} {z : α} {v : β}
    (p : Pivot z l.keys r.keys) (ha : Aligned l a) (hb : Aligned l b)
    (h : Cross (.fork z l r v) (pair a c) (pair b d) g) :
    Cross l a b g := by
  intro x y hxy hx
  rcases casesLT y z with hyz|hzy
  · specialize h hxy
    have hxz := Std.lt_of_le_of_lt hxy hyz
    simp only [at_fork,ite_eq_left hxz,ite_eq_left hyz] at h
    exact h hx
  · have ht : ∀ i ∈ l.keys, i ≤ y := fun i hi =>
      Std.le_trans (Std.le_of_lt (p.1 _ hi)) hzy
    rw [ha.full ht,hb.full ht]
    exact left_edge p ha hb h hx

theorem cross_right {l r : Tree α β} {a b c d : Counts} {g : Nat} {z : α} {v : β}
    (p : Pivot z l.keys r.keys) (hd : Aligned r d)
    (h : Cross (.fork z l r v) (pair a c) (pair b d) g)
    (he : mass b ≤ g + mass a) : Cross r c d (g + mass a - mass b) := by
  intro x y hxy hx
  rcases casesLT x z with hxz|hzx
  · have ht : ∀ i ∈ r.keys, x < i := fun i hi => Std.lt_of_lt_of_le hxz (p.2 _ hi)
    rw [hd.empty ht] at hx
    omega
  · specialize h hxy
    simp only [at_fork,ite_eq_right (Std.not_lt.mpr hzx),
      ite_eq_right (Std.not_lt.mpr (Std.le_trans hzx hxy))] at h
    omega

theorem won_right {l r : Tree α β} {a b c d : Counts} {g : Nat} {z : α} {v : β}
    (p : Pivot z l.keys r.keys) (ha : Aligned l a) (hb : Aligned l b)
    (h : Cross (.fork z l r v) (pair a c) (pair b d) g)
    (he : g + mass a < mass b) {y : α} (hy : ¬ y < z) :
    g + (mass a + atKey r c y) < mass b + atKey r d y := by
  obtain ⟨u,hu,hf⟩ := hb.last (by omega)
  have huz := p.1 u hu
  specialize h (Std.le_trans (Std.le_of_lt huz) (Std.not_lt.mp hy))
  simp only [at_fork,ite_eq_right hy,ite_eq_left huz,ha.full hf,hb.full hf] at h
  exact h he

def combine : Counts → Counts → Nat → Paid Counts
  | .leaf a,.leaf b,g => .unit (.leaf (max a (b-g)))
  | .node u a c,.node v b d,g =>
    if v ≤ g+u then .unit (.node u a c)
    else if g + mass a < mass b then
      (combine a b g).map (pair · d)
    else
      (combine c d (g + mass a - mass b)).map (pair a ·)
  | a,_,_ => .unit a

structure Combined (s : Tree α β) (a b : Counts) (g : Nat) (r : Paid Counts) : Prop where
  align : Aligned s r.val
  total : g + mass r.val = max (g + mass a) (mass b)
  scores : ∀ y, g + atKey s r.val y = max (g + atKey s a y) (atKey s b y)
  work : r.work ≤ s.depth + 1

theorem combine_ok {s : Tree α β} {a b : Counts} {g : Nat} (ha : Aligned s a)
    (hb : Aligned s b) (h : Cross s a b g) : Combined s a b g (combine a b g) := by
  induction ha generalizing b g with
  | nil =>
    cases hb
    simp only [combine,Paid.unit,Nat.zero_sub,Nat.max_self]
    exact ⟨.nil,by simp,by simp,Nat.le_refl _⟩
  | @tip x v n =>
    cases hb with
    | @tip _ _ m =>
      simp only [combine,Paid.unit]
      refine ⟨.tip,by simp only [mass_leaf]; omega,?_,Nat.le_refl _⟩
      intro y
      simp only [at_tip]
      split <;> omega
  | @fork z l r v a c p ha hc il ir =>
    cases hb with
    | @fork _ _ _ _ b d _ hb hd =>
      have hv := Aligned.fork (v := v) p ha hc
      have hw := Aligned.fork (v := v) p hb hd
      have eq : combine (pair a c) (pair b d) g =
          if mass b + mass d ≤ g + (mass a + mass c) then Paid.unit (pair a c)
          else if g + mass a < mass b then (combine a b g).map (pair · d)
          else (combine c d (g + mass a - mass b)).map (pair a ·) := by
        simp only [pair,combine]
      rw [eq]
      split
      · rename_i he
        refine ⟨hv,by simp only [Paid.unit,mass_pair]; omega,?_,Nat.le_add_left _ _⟩
        intro y
        have hh : ¬g + atKey (.fork z l r v) (pair a c) y <
            atKey (.fork z l r v) (pair b d) y := by
          intro hx
          have := end_wins hv hw h hx
          simp only [mass_pair] at this
          omega
        exact (Nat.max_eq_left (Nat.le_of_not_gt hh)).symm
      · split
        · rename_i win
          specialize il hb (cross_left p ha hb h)
          have ht := il.total
          refine ⟨.fork p il.align hd,?_,?_,?_⟩
          · simp only [Paid.map,mass_pair]
            omega
          · intro y
            have hl := il.scores y
            simp only [Paid.map,at_fork]
            split
            · exact hl
            · rename_i hy
              have := won_right p ha hb h win hy
              omega
          · have := il.work
            simp only [Tree.depth,Paid.map]
            omega
        · rename_i lose
          have he := Nat.le_of_not_gt lose
          specialize ir hd (cross_right p hd h he)
          have ht := ir.total
          refine ⟨.fork p ha ir.align,?_,?_,?_⟩
          · simp only [Paid.map,mass_pair]
            omega
          · intro y
            have hr := ir.scores y
            simp only [Paid.map,at_fork]
            split
            · have hn : ¬g + atKey l a y < atKey l b y :=
                fun hx => lose (left_edge p ha hb h hx)
              omega
            · omega
          · have := ir.work
            simp only [Tree.depth,Paid.map]
            omega

end Jumps
end DynamicLIS
