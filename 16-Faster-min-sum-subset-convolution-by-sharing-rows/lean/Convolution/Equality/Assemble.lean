module

public import Convolution.Equality.Pack

@[expose] public section
set_option autoImplicit false

/-!
Read all outputs of every chart and scatter the nonnegative counts.
Repeated coverage and equal input ranks are harmless. Only a zero test
is used during bit refinement.
-/

namespace MSSC.Query

def swap (q : Query) : Query := ⟨q.n,q.b,q.Y,q.X,q.Z⟩
def ranks (q : Query) := cross (List.range (q.n+1)) (List.range (q.n+1))
def profile (q : Query) (w : Nat × Nat) : Profile :=
  let b := min w.2 q.n
  let a := min w.1 (min b (q.n-b))
  ⟨a,b,q.n-(a+b),Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_left ..)⟩

def perMask (q : Query) (t : Profile) (D : Mask) :=
  (cube t.n).map fun s => (s,(q.chart t D).values (pack D s))
def collect (q : Query) (t : Profile) := t.masks.flatMap (q.perMask t)
def entries (q : Query) := q.ranks.flatMap (fun w => q.collect (q.profile w))
def result (q : Query) := scatter q.entries

variable {q : Query} {s a b D : Mask} {t : Profile}

theorem profile_dim (q : Query) (w : Nat × Nat) : (q.profile w).n=q.n := by
  simp only [profile,Profile.n]; omega

theorem undo (hs : s.length=t.n) (hD : D ∈ t.masks)
    (h : (q.chart t D).halfTable (pack D s) ≠ 0) :
    ∃ a b, Cut a b s ∧ q.X a + q.Y b = q.Z s := by
  have hd := (mem_layer.mp (Profile.valid_mask hD)).1
  obtain ⟨A,B,hc,e⟩ := Chart.sound h
  have h' := (pack_splits (hs.trans hd.symm)).symm.subset hc.mem
  obtain ⟨u,hu,ev⟩ := List.mem_map.mp h'
  have he := cut_of_mem hu
  refine ⟨_,_,he,?_⟩
  have ha := congrArg Prod.fst ev
  have hb := congrArg Prod.snd ev
  change pack D u.1=A at ha
  change pack D u.2=B at hb
  subst A B
  simpa only [chart,packed_read _ hd (he.len.1.trans hs),packed_read _ hd (he.len.2.trans hs),
    packed_read _ hd hs] using e

theorem show_mask (hs : s.length=t.n) (hc : Cut a b s)
    (ha : pop a=t.a) (hb : pop b=t.b) (e : q.X a + q.Y b = q.Z s) :
    ∃ D ∈ t.masks, (q.chart t D).halfTable (pack D s) ≠ 0 := by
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
  refine ⟨P,hP,Chart.report _ (hc.extract P false) (hc.extract P true)
    (show _=t.m by have := t.dim; omega) hd'
    (show _=t.A by unfold Profile.A; omega) (show _=t.B by unfold Profile.B; omega) hp hq ?_⟩
  change rearrange t.n P q.X (pack P a) + rearrange t.n P q.Y (pack P b) =
    rearrange t.n P q.Z (pack P s)
  rw [packed_read _ hl (hc.len.1.trans hs),packed_read _ hl (hc.len.2.trans hs),
      packed_read _ hl hs,e]

theorem ordered (hs : s ∈ cube q.n) (hc : Cut a b s) (he : pop a ≤ pop b)
    (e : q.X a + q.Y b = q.Z s) :
    ∃ w ∈ q.ranks, ∃ D ∈ (q.profile w).masks, (q.chart (q.profile w) D).halfTable (pack D s) ≠ 0 := by
  have hm := Nat.le_trans (Nat.le_of_eq hc.ranks) (Nat.le_trans (pop_le s)
    (Nat.le_of_eq (mem_cube.mp hs)))
  refine ⟨(pop a,pop b),mem_cross.mpr ⟨List.mem_range.mpr (by omega),List.mem_range.mpr (by omega)⟩,
    show_mask ((mem_cube.mp hs).trans (q.profile_dim _).symm) hc ?_ ?_ e⟩
  all_goals simp only [profile]; omega

theorem result_eq (hs : s ∈ cube q.n) :
    q.result s = total q.ranks (fun w => total (q.profile w).masks fun D =>
      (q.chart (q.profile w) D).values (pack D s)) := by
  rw [result,scatter_apply,entries,total_flatMap]
  apply total_congr
  intro w _
  rw [collect,total_flatMap]
  apply total_congr
  intro D _
  rw [perMask,total_map,total_one (nodup_cube _),profile_dim,ite_eq_left hs]

theorem result_nonzero (hs : s ∈ cube q.n) :
    q.result s ≠ 0 ↔ ∃ a b, Cut a b s ∧ q.X a + q.Y b = q.Z s := by
  rw [result_eq hs,total_nz (fun _ _ => total_nn fun _ _ => Chart.values_nn ..)]
  simp only [total_nz (fun _ _ => Chart.values_nn ..),Chart.values_nz]
  constructor
  · rintro ⟨w,_,D,hD,h|h⟩
    · exact undo ((mem_cube.mp hs).trans (q.profile_dim w).symm) hD h
    · obtain ⟨a,b,hc,he⟩ := undo (q := q.swap) ((mem_cube.mp hs).trans (q.profile_dim w).symm) hD h
      exact ⟨b,a,hc.exchange,(Int.add_comm ..).trans he⟩
  · rintro ⟨a,b,hc,e⟩
    rcases Nat.le_total (pop a) (pop b) with h|h
    · obtain ⟨w,hw,D,hD,hv⟩ := ordered hs hc h e
      exact ⟨w,hw,D,hD,.inl hv⟩
    · obtain ⟨w,hw,D,hD,hv⟩ := ordered (q := q.swap) hs hc.exchange h ((Int.add_comm ..).trans e)
      exact ⟨w,hw,D,hD,.inr hv⟩

end MSSC.Query
