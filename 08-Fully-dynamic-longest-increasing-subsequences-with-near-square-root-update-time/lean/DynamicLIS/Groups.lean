module

public import DynamicLIS.Merge

@[expose] public section

/-! Invariants for the persistent right-to-left construction of all rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

/-- The optimal capped length for first keys in K (or the empty chain).
    w is the part scanned so far. K may contain unscanned keys. -/
structure Group (w K t : List α) : Prop where
  sorted : Sorted t
  lower : ∀ x ∈ K, ∀ u, (x::u).IsSuffix w → ∀ y,
    rank (start x u) (.le y) ≤ rank t (.le y)
  upper : ∀ y, rank t (.le y) = 0 ∨
    ∃ x ∈ K, ∃ u, (x::u).IsSuffix w ∧ rank (start x u) (.le y) = rank t (.le y)

theorem Group.emptyKeys (w : List α) : Group w [] [] := by
  constructor
  · exact .nil
  · simp
  · simp

theorem Group.emptyWord (k : List α) : Group [] k [] := by
  constructor
  · exact .nil
  · intro x _ v hv
    have := hv.length_le
    simp at this
  · simp

theorem suffix_cases {x z : α} {u w : List α} (h : (x::u).IsSuffix (z::w)) :
    (x = z ∧ u = w) ∨ (x::u).IsSuffix w := by
  obtain ⟨r,h⟩ := h
  cases r with
  | nil => exact .inl (List.cons.inj h)
  | cons a r => exact .inr ⟨r,(List.cons.inj h).2⟩

theorem Group.outside {w K t : List α} {x : α} (h : Group w K t) (hx : x ∉ K) :
    Group (x::w) K t := by
  refine ⟨h.sorted,?_,?_⟩
  · intro z hz v hv
    rcases suffix_cases hv with ⟨rfl,_⟩|hv
    · exact False.elim (hx hz)
    · exact h.lower z hz v hv
  · intro y
    rcases h.upper y with hz|⟨z,hz,v,hv,he⟩
    · exact .inl hz
    · exact .inr ⟨z,hz,v,hv.trans (List.suffix_cons _ _),he⟩

theorem Group.singleton (x : α) (w : List α) : Group (x::w) [x] (start x w) := by
  refine ⟨start_sorted _ _,?_,?_⟩
  · intro z hz u hu y
    have he := List.mem_singleton.mp hz
    subst z
    rcases suffix_cases hu with ⟨_,rfl⟩|hu
    · exact Nat.le_refl _
    · have hv := (List.suffix_cons x u).trans hu
      obtain ⟨p,rfl⟩ := hv
      have hsub : (profile u (.le x)).Sublist (profile (p ++ u) (.le x)) := by
        simp only [profile,above_append]
        exact suffix_tails_sub _ _
      exact rank_sub (hsub.cons_cons x) _
  · intro y
    exact .inr ⟨x,by simp,w,⟨[],rfl⟩,rfl⟩

theorem Group.length {w K t : List α} (g : Group w K t) : t.length ≤ w.length := by
  by_cases he : t = []
  · simp [he]
  · have hex : ∃ a ∈ t, (Cut.all : Cut α).test a = true :=
      ⟨_,List.head_mem he,rfl⟩
    obtain ⟨z,hz,hp,hu⟩ := cut_floor hex
    have hr := rank_floor hp hu
    rw [rank_all] at hr
    rw [hr]
    rcases g.upper z with hh|⟨x,_,u,hx,hs⟩
    · omega
    · rw [← hs]
      exact Nat.le_trans (rank_le_length _ _) (Nat.le_trans (by
        have hl := tails_bound (above (.le x) u)
        have ht : (above (.le x) u).length ≤ u.length := List.length_filter_le _ _
        exact Nat.succ_le_succ (Nat.le_trans hl ht)) hx.length_le)

theorem Group.cross {w l r a b : List α} (hl : Group w l a) (hr : Group w r b)
    (hs : Sep l r) : Rising (beats a b) := by
  intro x y hxy hx
  rw [beats_iff] at hx ⊢
  rcases hr.upper x with h₀|⟨z,hz,v,hv,hzv⟩
  · omega
  · have hb := hr.lower z hz v hv y
    rcases hl.upper y with hh|⟨i,hi,u,hu,hiu⟩
    · have := rank_le_mono hxy b
      omega
    · have ha := hl.lower i hi u hu x
      have h₁ : (beats (start i u) (start z v) x).val = true :=
        (beats_iff _ _ _).mpr (by omega)
      have h₂ := (beats_iff _ _ _).mp (start_cross (hs i hi z hz) hu hv hxy h₁)
      omega

theorem Group.join {w l r a b : List α} {h : Nat} (hl : Group w l a) (hr : Group w r b)
    (hs : Sep l r) (hn : w.length < 2^h) : Group w (l ++ r) (merge h a b).val := by
  have hv := merge_rank hr.sorted (Nat.lt_of_le_of_lt hr.length hn) (hl.cross hr hs)
  refine ⟨merge_sorted _ hl.sorted hr.sorted,?_,?_⟩
  · intro x hx u hu y
    rw [hv]
    rcases List.mem_append.mp hx with hx|hx
    · have := hl.lower x hx u hu y
      omega
    · have := hr.lower x hx u hu y
      omega
  · intro y
    rw [hv]
    rcases Nat.le_total (rank a (.le y)) (rank b (.le y)) with he|he
    · rw [Nat.max_eq_right he]
      rcases hr.upper y with hz|⟨x,hx,u,hu,hf⟩
      · exact .inl hz
      · exact .inr ⟨x,List.mem_append_right _ hx,u,hu,hf⟩
    · rw [Nat.max_eq_left he]
      rcases hl.upper y with hz|⟨x,hx,u,hu,hf⟩
      · exact .inl hz
      · exact .inr ⟨x,List.mem_append_left _ hx,u,hu,hf⟩

theorem choose_occurrence {x : α} {s w : List α} (h : (x::s).Sublist w) :
    ∃ u, (x::u).IsSuffix w ∧ s.Sublist u := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    rcases List.sublist_cons_iff.mp h with h|⟨r,h',hs⟩
    · obtain ⟨u,hu,hsub⟩ := ih h
      exact ⟨u,hu.trans (List.suffix_cons _ _),hsub⟩
    · obtain ⟨rfl,rfl⟩ := List.cons.inj h'
      exact ⟨w,⟨[],rfl⟩,hs⟩

theorem Group.asProfile {w K t : List α} {p : Cut α} (g : Group w (above p K) t)
    (hk : w ⊆ K) : t = profile w p := by
  apply eq_of_ranks g.sorted (tails_sorted _)
  intro y
  have hb := best_tails (above p w) (.le y)
  apply Nat.le_antisymm
  · rcases g.upper y with hz|⟨x,hx,u,hu,he⟩
    · omega
    · rw [← he]
      rcases casesLE x y with hxy|hyx
      · obtain ⟨s,hs,hl⟩ := start_witness u hxy
        have hn := (mem_above.mp hx).2
        have hsub := hs.sub.trans hu.sublist
        have hsub' : (x::s).Sublist (above p w) := by
          refine above_sub hsub fun z hz h => hn ?_
          rcases List.mem_cons.mp hz with rfl|hz
          · exact h
          · exact p.down ((List.pairwise_cons.mp hs.inc).1 _ hz) h
        rw [← hl]
        exact hb.2 _ ⟨hsub',hs.inc,hs.cap⟩
      · rw [start_zero _ hyx]
        exact Nat.zero_le _
  · obtain ⟨s,hs,hl⟩ := hb.1
    change rank (tails (above p w)) (.le y) ≤ _
    rw [← hl]
    cases s with
    | nil => exact Nat.zero_le _
    | cons x s =>
      obtain ⟨u,hu,hsub⟩ := choose_occurrence (hs.sub.trans List.filter_sublist)
      obtain ⟨hx,hn⟩ := mem_above.mp (hs.sub.subset (a := x) (by simp))
      have hx' : x ∈ above p K := mem_above.mpr ⟨hk hx,hn⟩
      exact Nat.le_trans (start_bound hsub hs.inc hs.cap) (g.lower x hx' u hu y)

end DynamicLIS
