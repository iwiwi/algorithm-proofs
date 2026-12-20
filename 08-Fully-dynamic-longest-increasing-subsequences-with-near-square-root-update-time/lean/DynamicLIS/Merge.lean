module

public import DynamicLIS.Order

@[expose] public section

/-! Combining two sets of starting positions by a single persistent splice. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def beats (a b : List α) (y : α) : Paid Bool :=
  .unit (decide (rank a (.le y) < rank b (.le y)))

@[simp] theorem beats_iff (a b : List α) (y : α) :
    (beats a b y).val = true ↔ rank a (.le y) < rank b (.le y) := by
  simp [beats,Paid.unit]

def merge (h : Nat) (a b : List α) : Paid (List α) :=
  (seek (beats a b) h b).map (splice a b)

theorem merge_work (h : Nat) (a b : List α) : (merge h a b).work ≤ 2*h + 2 := by
  have := seek_work (f := beats a b) (p := 1) (fun _ => Nat.le_refl 1) h b
  simp only [merge,Paid.map]
  omega

theorem merge_sorted (h : Nat) {a b : List α} (ha : Sorted a) (hb : Sorted b) :
    Sorted (merge h a b).val := splice_sorted ha hb _

theorem merge_mem {h : Nat} {a b : List α} {z : α} (hz : z ∈ (merge h a b).val) :
    z ∈ a ∨ z ∈ b := splice_mem hz

theorem first_beat_tie {a b : List α} {x : α} (hb : Sorted b)
    (hx : ∀ y, x ≤ y ↔ rank a (.le y) < rank b (.le y)) :
    rank a (.lt x) = rank b (.lt x) := by
  have h₁ := (hx x).mp (Std.le_refl _)
  have h₂ := rank_jump hb x
  have h₃ := rank_lt_le x a
  apply Nat.le_antisymm
  · omega
  · by_cases hn : rank a (.lt x) < rank b (.lt x)
    · obtain ⟨y, _,hp,hy⟩ := rank_witness hn
      exact False.elim (Std.not_lt.mpr ((hx y).mpr hy) ((Cut.lt_test _ _).mp hp))
    · omega

/-- The merge performs a maximum of rank functions. Strict victory is
    essential in the crossing test used here. -/
theorem merge_rank {h : Nat} {a b : List α} (hb : Sorted b) (hl : b.length < 2^h)
    (hm : Rising (beats a b)) (y : α) :
    rank (merge h a b).val (.le y) = max (rank a (.le y)) (rank b (.le y)) := by
  have hw : ∀ y, (beats a b y).val → ∃ x ∈ b, x ≤ y ∧ (beats a b x).val := by
    intro z hz
    obtain ⟨x,hx,hp,hx'⟩ := rank_witness ((beats_iff _ _ _).mp hz)
    exact ⟨x,hx,(Cut.le_test _ _).mp hp,(beats_iff _ _ _).mpr hx'⟩
  have hv := seek_exact hm hb hl hw
  simp only [merge, Paid.map]
  cases hc : (seek (beats a b) h b).val with
  | none =>
    specialize hv y
    simp [hc,triggered] at hv
    rw [splice]
    omega
  | some x =>
    have hx : ∀ z, x ≤ z ↔ rank a (.le z) < rank b (.le z) := by
      intro z
      simpa [hc,triggered] using hv z
    rcases casesLE x y with hxy|hyx
    · rw [splice_after a b hxy (first_beat_tie hb hx)]
      have := (hx y).mp hxy
      omega
    · rw [splice_before a b hyx]
      have hn : ¬rank a (.le y) < rank b (.le y) :=
        fun ht => Std.not_lt.mpr ((hx y).mpr ht) hyx
      omega

/-- A row for a specified first occurrence, with w its strict suffix. -/
def start (x : α) (w : List α) := x :: profile w (.le x)

theorem profile_mem {p : Cut α} {w : List α} {z : α} (hz : z ∈ profile w p) :
    z ∈ w ∧ ¬p.test z = true := by
  have hm : z ∈ above p w := (mem_run hz).resolve_left (by simp)
  exact mem_above.mp hm

theorem start_sorted (x : α) (w : List α) : Sorted (start x w) := by
  refine List.pairwise_cons.mpr ⟨?_,tails_sorted _⟩
  intro z hz
  have hn := (profile_mem hz).2
  exact (casesLE z x).resolve_left fun h => hn ((Cut.le_test _ _).mpr h)

theorem start_ge {z x : α} {w : List α} (h : z ∈ start x w) : x ≤ z := by
  rcases List.mem_cons.mp h with rfl|h
  · exact Std.le_refl _
  · exact Std.le_of_lt ((List.pairwise_cons.mp (start_sorted x w)).1 _ h)

theorem start_score (w : List α) {x y : α} (h : x ≤ y) :
    rank (start x w) (.le y) = rank (profile w (.le x)) (.le y) + 1 := by
  simp [start,rank_cons,h]

theorem start_zero (w : List α) {x y : α} (h : y < x) :
    rank (start x w) (.le y) = 0 := zero_of_before (start_sorted x w) h

/-- A chain starting with x, if feasible, can use exactly a chain from
    later letters strictly above x. -/
theorem start_witness (w : List α) {x y : α} (h : x ≤ y) :
    ∃ s, Chain (x::w) (.le y) (x::s) ∧ (x::s).length = rank (start x w) (.le y) := by
  obtain ⟨s,hs,hl⟩ := (best_tails (above (.le x) w) (.le y)).1
  refine ⟨s,⟨(hs.sub.trans List.filter_sublist).cons_cons _,List.pairwise_cons.mpr
    ⟨?_,hs.inc⟩,?_⟩,?_⟩
  · intro z hz
    have hn := (mem_above.mp (hs.sub.subset hz)).2
    exact (casesLE z x).resolve_left fun hle => hn ((Cut.le_test _ _).mpr hle)
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (Cut.le_test _ _).mpr h
    · exact hs.cap z hz
  · rw [List.length_cons, start_score w h, hl]
    rfl

theorem start_bound {w s : List α} {x y : α} (hs : s.Sublist w)
    (hi : Sorted (x::s)) (hc : ∀ z ∈ x::s, (Cut.le y).test z = true) :
    (x::s).length ≤ rank (start x w) (.le y) := by
  have hsub : s.Sublist (above (.le x) w) := by
    refine above_sub hs fun z hz hp => ?_
    exact Std.not_lt.mpr ((Cut.le_test _ _).mp hp) ((List.pairwise_cons.mp hi).1 _ hz)
  have h := (best_tails (above (.le x) w) (.le y)).2 s
    ⟨hsub,(List.pairwise_cons.mp hi).2,fun z hz => hc z (by simp [hz])⟩
  rw [start_score w ((Cut.le_test _ _).mp (hc x (by simp)))]
  exact Nat.succ_le_succ h

theorem start_compare_early {x z : α} (hxz : x < z) (u v : List α) (y : α) :
    rank (start z v) (.le y) ≤ rank (start x (u ++ z::v)) (.le y) := by
  rcases casesLE z y with h|h
  · obtain ⟨s,hs,hl⟩ := start_witness v h
    have hxy := Std.le_trans (Std.le_of_lt hxz) h
    have hs' : (z::s).Sublist (above (.le x) (u ++ z::v)) := by
      refine above_sub (hs.sub.trans (List.sublist_append_right _ _)) ?_
      intro a ha hp
      have hxa : x < a := by
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hxz
        · exact lt_trans hxz ((List.pairwise_cons.mp hs.inc).1 _ ha)
      exact Std.not_lt.mpr ((Cut.le_test _ _).mp hp) hxa
    have hb := (best_tails _ (.le y)).2 _ ⟨hs',hs.inc,hs.cap⟩
    rw [start_score _ hxy,← hl]
    exact Nat.le_succ_of_le hb
  · rw [start_zero v h]
    exact Nat.zero_le _

theorem start_compare_late {x z a b : α} (hxz : x < z) (hab : a ≤ b)
    (u v : List α)
    (h : rank (start x v) (.le a) < rank (start z (u ++ x::v)) (.le a)) :
    rank (start x v) (.le b) < rank (start z (u ++ x::v)) (.le b) := by
  rcases casesLE z a with hza|haz
  · have hxa := Std.le_trans (Std.le_of_lt hxz) hza
    rw [start_score _ hxa, start_score _ hza] at h
    rw [start_score _ (Std.le_trans hxa hab), start_score _ (Std.le_trans hza hab)]
    have he : u ++ x::v = (u ++ [x]) ++ v := by simp
    rw [he] at h ⊢
    have hstep (i j : α) (hij : i ≤ j) : ∀ t, (Cut.le i).test t → (Cut.le j).test t := by
      simp only [Cut.le_test]
      exact fun _ ht => Std.le_trans ht hij
    have := anti_monge (hstep _ _ (Std.le_of_lt hxz)) (hstep _ _ hza)
      (hstep _ _ hab) (u ++ [x]) v
    omega
  · rw [start_zero _ haz] at h
    omega

/-- Two starts of different values in a common word. -/
theorem start_cross {w u v : List α} {x z : α} (hxz : x < z)
    (hx : (x::u).IsSuffix w) (hz : (z::v).IsSuffix w) : Rising (beats (start x u) (start z v)) := by
  obtain ⟨l,hl⟩ := hx
  obtain ⟨r,hr⟩ := hz
  intro a b hab ha
  rw [beats_iff] at ha ⊢
  rcases List.append_eq_append_iff.mp (hl.trans hr.symm) with
    ⟨p,_,hp⟩|⟨p,_,hp⟩
  · cases p with
    | nil =>
      have he := (List.cons.inj hp).1
      exact False.elim (irref z (he ▸ hxz))
    | cons i p =>
      have he := (List.cons.inj hp).2
      rw [he] at ha
      exact False.elim (Nat.not_lt.mpr (start_compare_early hxz p v a) ha)
  · cases p with
    | nil =>
      have he := (List.cons.inj hp).1
      exact False.elim (irref x (he ▸ hxz))
    | cons i p =>
      have he := (List.cons.inj hp).2
      rw [he] at ha ⊢
      exact start_compare_late hxz hab p u ha

end DynamicLIS
