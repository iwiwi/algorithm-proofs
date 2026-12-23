module

public import Convolution.Equality.Layers
public import Convolution.Cover.Work

@[expose] public section
set_option autoImplicit false

/-! Reindex every input array. Packing preserves the entire collection of
ordered splits, so equalities hold with their full multiplicity. -/

namespace MSSC

structure Query where
  n : Nat
  b : Nat
  X : Table
  Y : Table
  Z : Table

namespace Query

def data (q : Query) := (q.n,q.b,q.X,q.Y,q.Z)
def bounded (q : Query) := ∀ a,
    (q.X a).natAbs ≤ 2^q.b ∧ (q.Y a).natAbs ≤ 2^q.b ∧ (q.Z a).natAbs ≤ 2^q.b

def rearrange (n : Nat) (D : Mask) (f : Table) :=
  scatter ((cube n).map fun a => (pack D a,f a))

def chart (q : Query) (x : Profile) (D : Mask) : Chart :=
  ⟨x.spec,q.b,rearrange x.n D q.X,rearrange x.n D q.Y,rearrange x.n D q.Z⟩

variable {x : Profile} {D s : Mask} {n : Nat} {q : Query}

theorem packed_read (f : Table) (hD : D.length = n) (hs : s.length = n) :
    rearrange n D f (pack D s) = f s := by
  rw [rearrange,scatter_apply,total_map,total_single (nodup_cube _) (mem_cube.mpr hs)]
  · simp
  · intro a ha ne
    exact ite_eq_right (fun e => ne (pack_inj ((mem_cube.mp ha).trans hD.symm)
      (hs.trans hD.symm) e))

theorem rearrange_le {f : Table} (b : Nat) (hf : ∀ s, (f s).natAbs ≤ b)
    (hD : D.length = n) (z : Mask) : (rearrange n D f z).natAbs ≤ b := by
  by_cases he : ∃ s ∈ cube n, pack D s = z
  · obtain ⟨s,hs,rfl⟩ := he
    rw [packed_read _ hD (mem_cube.mp hs)]
    exact hf s
  · rw [rearrange,scatter_apply,total_map,total_vanish]
    · exact Nat.zero_le _
    · intro s hs
      exact ite_eq_right (fun e => he ⟨s,hs,e⟩)

theorem bounded.chart (h : q.bounded) (hD : D.length = x.n) : (q.chart x D).bounded :=
  fun z => ⟨rearrange_le _ (fun v => (h v).1) hD z,
      rearrange_le _ (fun v => (h v).2.1) hD z,rearrange_le _ (fun v => (h v).2.2) hD z⟩

theorem perm_by_size {A : Type} [DecidableEq A] {xs ys : List A}
    (h : xs.Nodup) (sub : xs ⊆ ys) (len : xs.length = ys.length) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero len.symm]
  | cons a xs ih =>
    obtain ⟨ha,hh⟩ := List.nodup_cons.mp h
    have e := List.perm_cons_erase (sub (List.mem_cons_self ..))
    apply List.Perm.trans _ e.symm
    apply List.Perm.cons
    apply ih hh
    · intro b hb
      have g := e.subset (sub (List.mem_cons_of_mem _ hb))
      exact (List.mem_cons.mp g).resolve_left (fun h => ha (h ▸ hb))
    · exact Nat.succ.inj (len.trans e.length_eq)

def packBoth (D : Mask) (u : Pair) : Pair := (pack D u.1,pack D u.2)

theorem pack_splits (h : s.length = D.length) :
    ((splits s).map (packBoth D)).Perm (splits (pack D s)) := by
  apply perm_by_size
  · apply nodup_image (nodup_splits _)
    intro a ha b hb e
    have h₁ := (cut_of_mem ha).len
    have h₂ := (cut_of_mem hb).len
    exact Prod.ext (pack_inj (h₁.1.trans h) (h₂.1.trans h) (congrArg Prod.fst e))
      (pack_inj (h₁.2.trans h) (h₂.2.trans h) (congrArg Prod.snd e))
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact ((cut_of_mem hu).pack D).mem
  · rw [List.length_map,length_splits,length_splits,pack,pop_append,extract_sum h]

end Query

theorem Cut.exchange {a b s : Mask} (h : Cut a b s) : Cut b a s := by
  induction h with
  | nil => exact .nil
  | outside _ ih => exact .outside ih
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih

theorem meet_comm (a b : Mask) : meet a b = meet b a := by
  induction a generalizing b with
  | nil => simp [meet]
  | cons x a ih =>
    cases b with
    | nil => simp [meet]
    | cons y b => rw [meet_cons,meet_cons,ih,Bool.and_comm]

theorem total_nn {A : Type} {l : List A} {f : A → Int} (h : ∀ u ∈ l, 0 ≤ f u) :
    0 ≤ total l f := by simpa using total_le (f := fun _ => 0) h

theorem total_nz {A : Type} {l : List A} {f : A → Int} (h : ∀ u ∈ l, 0 ≤ f u) :
    total l f ≠ 0 ↔ ∃ u ∈ l, f u ≠ 0 := by
  rw [Ne,nonneg_total_zero h]
  simp

namespace Chart

def exchange (q : Chart) : Chart := ⟨q.plan,q.b,q.Y,q.X,q.Z⟩

theorem bounded.exchange {q : Chart} (hq : q.bounded) : q.exchange.bounded :=
  fun a => ⟨(hq a).2.1,(hq a).1,(hq a).2.2⟩

def halfTable (q : Chart) := scatter (q.records q.plan.k)
def values (q : Chart) (s : Mask) := q.halfTable s + q.exchange.halfTable s

theorem count_nn (q : Chart) (z : Cell) : 0 ≤ q.count z :=
  total_nn fun _ _ => by split <;> decide

theorem count_nz (q : Chart) (z : Cell) :
    q.count z ≠ 0 ↔ ∃ u ∈ cuts z.2 q.plan.x, q.x z u + q.y z u = q.target z := by
  rw [count,total_nz (by intros; split <;> decide)]
  simp

theorem half_nn (q : Chart) (s : Mask) : 0 ≤ q.halfTable s := by
  rw [halfTable,scatter_apply,records,total_map]
  apply total_nn
  intro z _
  split
  · exact count_nn ..
  · exact Int.le_refl _

theorem half_nz (q : Chart) (s : Mask) :
    q.halfTable s ≠ 0 ↔ ∃ z ∈ q.domain q.plan.k, z.output = s ∧
      ∃ u ∈ cuts z.2 q.plan.x, q.x z u + q.y z u = q.target z := by
  rw [halfTable,scatter_apply,records,total_map,total_nz]
  · simp [ite_eq_right_iff,count_nz]
  · intro z _
    split
    · exact count_nn ..
    · exact Int.le_refl _

theorem values_nn (q : Chart) (s : Mask) : 0 ≤ q.values s :=
  Int.add_nonneg (half_nn ..) (half_nn ..)

theorem values_nz (q : Chart) (s : Mask) :
    q.values s ≠ 0 ↔ q.halfTable s ≠ 0 ∨ q.exchange.halfTable s ≠ 0 := by
  have := q.half_nn s
  have := q.exchange.half_nn s
  unfold values; omega

theorem sound {q : Chart} {s : Mask} (h : q.halfTable s ≠ 0) :
    ∃ a b, Cut a b s ∧ q.X a + q.Y b = q.Z s := by
  obtain ⟨z,hz,rfl,u,hu,he⟩ := (q.half_nz s).mp h
  have ha := (mem_rows.mp (mem_cells.mp (List.mem_filter.mp hz).1).1).2
  have hb := cut_of_mem (List.mem_filter.mp hu).1
  exact ⟨_,_,ha.append hb,he⟩

theorem report (q : Chart) {i j a b s t : Mask}
    (h : Cut i j s) (g : Cut a b t) (hs : s.length=q.plan.m) (ht : t.length=q.plan.d)
    (hi : pop i=q.plan.A) (hj : pop j=q.plan.B) (ha : pop a=q.plan.x) (hb : pop b=q.plan.y)
    (e : q.X (i++a) + q.Y (j++b) = q.Z (s++t)) : q.halfTable (s++t) ≠ 0 := by
  have hr : (i,j) ∈ rows q.plan.m := mem_rows.mpr (by simp [h.union_eq,hs,h])
  have hm : ((i,j),t) ∈ q.domain q.plan.k := by
    apply List.mem_filter.mpr
    exact ⟨mem_cells.mpr ⟨hr,ht,by rw [← g.ranks,ha,hb]; exact q.plan.inside⟩,
      by simp [eligible,broad,h.union_eq,← h.ranks,hi,hj]⟩
  apply (q.half_nz _).mpr
  refine ⟨_,hm,by simp [Cell.output,h.union_eq],(a,b),?_,?_⟩
  · exact List.mem_filter.mpr ⟨g.mem,decide_eq_true ha⟩
  · simpa only [x,y,target,Cell.output,Cell.left,Cell.right,h.union_eq] using e

end Chart
end MSSC
