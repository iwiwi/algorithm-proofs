module

public import Convolution.Wide.Filter

@[expose] public section
set_option autoImplicit false

/-! An equality count alone would not suffice for later refinements.
Here we use coverage of each individual cut by the list of differences. -/

namespace MSSC.Wide

theorem entry (q : Chart) {i j a b s t : Mask}
    (h : Cut i j s) (g : Cut a b t) (hs : s.length=q.plan.m) (ht : t.length=q.plan.d)
    (hi : pop i=q.plan.A) (hj : pop j=q.plan.B) (ha : pop a=q.plan.x) (hb : pop b=q.plan.y) :
    q.X (i++a) + q.Y (j++b) - q.Z (s++t) ∈ off q (s++t) := by
  have hr : (i,j) ∈ rows q.plan.m := mem_rows.mpr (by simp [h.union_eq,hs,h])
  have hm : ((i,j),t) ∈ q.domain q.plan.k := by
    apply List.mem_filter.mpr
    exact ⟨mem_cells.mpr ⟨hr,ht,by rw [← g.ranks,ha,hb]; exact q.plan.inside⟩,
      by simp [eligible,broad,h.union_eq,← h.ranks,hi,hj]⟩
  refine List.mem_flatMap.mpr ⟨_,hm,?_⟩
  simp only [Cell.output,h.union_eq,↓reduceIte]
  refine List.mem_map.mpr ⟨(a,b),List.mem_filter.mpr ⟨g.mem,decide_eq_true ha⟩,?_⟩
  simp only [Chart.residual,Chart.x,Chart.y,Chart.target,Cell.output,Cell.left,Cell.right,h.union_eq]

open Query
variable {q : Query} {s a b : Mask} {t : Profile}

theorem in_part (hs : s.length=t.n) (hc : Cut a b s)
    (ha : pop a=t.a) (hb : pop b=t.b) :
    ∃ D ∈ t.masks, q.X a + q.Y b - q.Z s ∈ off (q.chart t D) (pack D s) := by
  obtain ⟨P,hP,hx,hy⟩ := t.dispatch hs hc ha hb
  obtain ⟨hl,hd⟩ := mem_layer.mp (Profile.valid_mask hP)
  have h := hs.trans hl.symm
  have hl' := (extract_size h).1
  have hd' := (extract_size h).2
  rw [hl,hd] at hl'
  rw [hd] at hd'
  have hp : pop (extractBits true P a)=t.x := by rw [(extract_pop ..).2,meet_comm,hx]
  have hq : pop (extractBits true P b)=t.y := by rw [(extract_pop ..).2,meet_comm,hy]
  have ea := extract_sum (hc.len.1.trans h)
  have eb := extract_sum (hc.len.2.trans h)
  have e := entry (q.chart t P) (hc.extract P false) (hc.extract P true)
    (show _=t.m by have := t.dim; omega) hd'
    (show _=t.A by unfold Profile.A; omega) (show _=t.B by unfold Profile.B; omega) hp hq
  change rearrange t.n P q.X (pack P a) + rearrange t.n P q.Y (pack P b) -
    rearrange t.n P q.Z (pack P s) ∈ off _ _ at e
  rw [packed_read _ hl (hc.len.1.trans hs),packed_read _ hl (hc.len.2.trans hs),
      packed_read _ hl hs] at e
  exact ⟨_,hP,e⟩

theorem in_order (hs : s ∈ cube q.n) (hc : Cut a b s) (he : pop a ≤ pop b) :
    ∃ w ∈ q.ranks, ∃ D ∈ (q.profile w).masks,
      q.X a + q.Y b - q.Z s ∈ off (q.chart (q.profile w) D) (pack D s) := by
  have hm := Nat.le_trans (Nat.le_of_eq hc.ranks) (Nat.le_trans (pop_le s)
    (Nat.le_of_eq (mem_cube.mp hs)))
  refine ⟨(pop a,pop b),mem_cross.mpr ⟨List.mem_range.mpr (by omega),List.mem_range.mpr (by omega)⟩,
    in_part ((mem_cube.mp hs).trans (q.profile_dim _).symm) hc ?_ ?_⟩
  all_goals simp only [Query.profile]; omega

theorem in_all (hs : s ∈ cube q.n) (hc : Cut a b s) : q.X a + q.Y b - q.Z s ∈ allRows q := by
  refine List.mem_flatMap.mpr ⟨s,hs,List.mem_flatMap.mpr ?_⟩
  rcases Nat.le_total (pop a) (pop b) with h|h
  · obtain ⟨w,hw,D,hD,hv⟩ := in_order hs hc h
    exact ⟨w,hw,List.mem_flatMap.mpr ⟨D,hD,List.mem_append.mpr (.inl hv)⟩⟩
  · obtain ⟨w,hw,D,hD,hv⟩ := in_order (q := q.swap) hs hc.exchange h
    rw [Int.add_comm]
    exact ⟨w,hw,List.mem_flatMap.mpr ⟨D,hD,List.mem_append.mpr (.inr hv)⟩⟩

def chosen (q : Query) := modulus q (rounds q)

theorem individual (hq : q.bounded) (hs : s ∈ cube q.n) (hc : Cut a b s)
    (h : (chosen q:Int) ∣ q.X a + q.Y b - q.Z s) : q.X a + q.Y b = q.Z s := by
  by_cases hne : q.X a + q.Y b = q.Z s
  · exact hne
  have e : 1 ≤ noise q (modulus q (rounds q)) :=
    (show hit True ≤ noise q (modulus q (rounds q)) from
      union_cost (p := fun d => bad d (modulus q (rounds q))) fun _ =>
        ⟨_,in_all hs hc,h,by omega⟩)
  rw [clean hq] at e
  omega

end MSSC.Wide
