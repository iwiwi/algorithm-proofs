module

public import Convolution.Flow.Room

@[expose] public section
set_option autoImplicit false

/-! Restrict a prefix before forming a Cartesian product. This
avoids a materialization of all cells of the chart. -/

namespace MSSC

theorem cross_filter {A B : Type} (l : List A) (r : List B) (f : A → Bool) :
    cross (l.filter f) r = (cross l r).filter (fun z => f z.1) := by
  unfold cross
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp [List.filter_map,Function.comp_def,h,ih]
    rw [List.filter_eq_self.mpr (by intros; rfl : ∀ x ∈ r, (fun _ => true) x = true)]

def requestedRows (m a b : Nat) := (rows m).filter fun r => eligible a b (r,[])

theorem eligible_cross (m a b d k : Nat) :
    cross (requestedRows m a b) (layer d k) =
      (cells m d k).filter (eligible a b) := by
  rw [requestedRows,cross_filter,cells]
  rfl

theorem requested_le (t : SplitPlan) :
    (requestedRows t.m t.A t.B).length ≤ t.filtered := by
  have hn := (nodup_rows t.m).filter (fun r => eligible t.A t.B (r,[]))
  rw [SplitPlan.filtered]
  apply Nat.le_min.mpr
  constructor
  · unfold SplitPlan.rowCount
    rw [← useful_card]
    apply List.Nodup.length_le_of_subset hn
    intro r hr
    obtain ⟨h,hb⟩ := List.mem_filter.mp hr
    exact List.mem_filter.mpr ⟨h,eligible_broad hb⟩
  · rw [← chosen_card]
    apply List.Nodup.length_le_of_subset hn
    intro r hr
    obtain ⟨h,hb⟩ := List.mem_filter.mp hr
    simp only [eligible,broad,Bool.and_eq_true,decide_eq_true_eq] at hb
    obtain ⟨hl,hc⟩ := mem_rows.mp h
    exact List.mem_filter.mpr ⟨mem_parts.mpr ⟨mem_layer.mpr ⟨hl,hb.1⟩,hc⟩,
      decide_eq_true (by have := hc.ranks; omega)⟩

variable {I A : Type} [Model A] {n m b k : I → Nat} {x : I → A} {q : I → Chart}
  {t : I → SplitPlan}

def useful_work (hm : Param n x m) (hb : Param n x b) :
    Batch n x (fun i => useful (m i) (b i)) (fun i => 3^m i) :=
  (hm.fast.rows hm.poly).filter (f := fun i => broad (b i))
    ((hb.known.member _).broad ((ShortRows.rows hm.poly).arg x))

def Configured.requested (h : Configured n x t) :
    Batch n x (fun i => requestedRows (t i).m (t i).A (t i).B) (fun i => 3^(t i).m) := by
  let l i := rows (t i).m
  have hr := (ShortRows.rows h.m.poly).arg x
  have hs := hr.pair (Known.nil (B := Bool) _)
  exact (h.m.fast.rows h.m.poly).filter (f := fun i r => eligible (t i).A (t i).B (r,[]))
    (hs.eligible (h.left.known.member l) (h.right.known.member l))

def Configured.active (h : Configured n x t) (hk : Param n x k)
    (ok : ∀ i, k i = (t i).k) :
    Batch n x (fun i => cross (requestedRows (t i).m (t i).A (t i).B)
      (layer (t i).d (k i))) (fun i => (t i).room) := by
  apply (h.requested.grow (.by_le fun _ => SplitPlan.prefixRoom _)).cross
    ((layer_work h.d hk.known).grow (.by_le fun i => Nat.le_trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _) (t i).partsRoom))
  apply Within.by_le
  intro i
  rw [ok]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (requested_le _)) (t i).cellRoom

def Provided.roomDomain (h : Provided n x q) (hk : Param n x k)
    (ok : ∀ i, k i = (q i).plan.k) :
    Batch n x (fun i => (q i).domain (k i)) (fun i => (q i).plan.room) :=
  (h.plan.active hk ok).change fun _ => eligible_cross ..

def Provided.endDomain (h : Provided n x q) (hk : Param n x k)
    (ok : ∀ i, k i = (q i).plan.k) :
    Batch n x (fun i => (q i).domain (k i)) (fun i => (q i).plan.endRoom) :=
  (h.roomDomain hk ok).grow (.by_le fun _ => SplitPlan.finalRoom _)

end MSSC
