module
public import Reach.ApexRun

@[expose] public section

/-! The outgoing darts of a class and the endpoints charged to the common reserve. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

def rim (N : Tree Nat) (C : Foil.Sheet) := C.filter fun t => !matchAt N t
def flagged (T : Foil.Tags) (t : Foil.Row) := (Foil.decision T (Foil.out t).2.2).2
def fringe (S T k i) := rim (here S T k) (localRows S T k i)
def reserve (S T k i) := (localRows S T k i).filter (flagged T)
def mass (S T k i) := (reserve S T k i).length

theorem local_nd (q : S.Nodup) (T k i) : (localRows S T k i).Nodup := by
  rw [localRows,group_filter]
  exact (List.reverse_perm _).nodup_iff.mpr (q.filter _)

theorem local_spec (g : Foil.Table p r u v j S) (t : Foil.Row) :
    t ∈ localRows S T k i ↔
      ∃ w, idAt v S T k (site p w) = i ∧ Foil.form p r u v j w = t :=
  grouped g _ _ _

theorem fringe_spec (g : Foil.Table p r u v j S) (t : Foil.Row) :
    t ∈ fringe S T k i ↔ ∃ w, idAt v S T k (site p w) = i ∧
      idAt v S T k (site p (twin w)) ≠ i ∧ Foil.form p r u v j w = t := by
  rw [fringe,rim,List.mem_filter,local_spec g,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨⟨w,h,rfl⟩,e⟩
    exact ⟨w,h,fun u => e ((match_form w).mpr (h.trans u.symm)),rfl⟩
  rintro ⟨w,h,m,rfl⟩
  exact ⟨⟨w,h,rfl⟩,fun e => m (((match_form w).mp e).symm.trans h)⟩

theorem reserve_spec (g : Foil.Table p r u v j S) (t : Foil.Row) :
    t ∈ reserve S T k i ↔ ∃ w, idAt v S T k (site p w) = i ∧
      Foil.red T u w.1 ∧ Foil.form p r u v j w = t := by
  rw [reserve,List.mem_filter,local_spec g]
  constructor
  · rintro ⟨⟨w,h,rfl⟩,e⟩
    exact ⟨w,h,e,rfl⟩
  rintro ⟨w,h,m,rfl⟩
  exact ⟨⟨w,h,rfl⟩,m⟩

theorem fringe_le (S T k i) : (fringe S T k i).length ≤ (localRows S T k i).length :=
  List.length_filter_le ..
theorem mass_le (S T k i) : mass S T k i ≤ (localRows S T k i).length :=
  List.length_filter_le ..

theorem darts_bound {K : List E} {C : Foil.Sheet} (q : C.Nodup)
    (sub : ∀ t ∈ C, ∃ w, w.1 ∈ K ∧ Foil.form p r u v j w = t) :
    C.length ≤ 2*K.length := by
  rw [←all_length,←List.length_map (f:=Foil.form p r u v j)]
  apply Same.smaller q
  intro t m
  obtain ⟨w,h,e⟩ := sub t m
  exact List.mem_map.mpr ⟨w,(darts_in w K).mpr h,e⟩

variable [DecidableEq V] [DecidableEq F]
namespace Base
variable (g : Base p d r u v j S T L H U W)
include g

theorem leaf_size (q : S.Nodup) (a : i ∈ nodes S (layer S T 0)) :
    (localRows S T 0 i).length ≤ 6 := by
  obtain ⟨x,h⟩ := g.key.mp a
  change idAt v S T 0 x = i at h
  rw [Tower.leaf] at h
  refine Nat.le_trans (darts_bound (p:=p) (r:=r) (u:=u) (v:=v) (j:=j)
    (K:=star p x L) (local_nd q ..) ?_) (Nat.mul_le_mul_left _ (g.cubic x))
  intro t m
  obtain ⟨w,e,rfl⟩ := (local_spec g.tower.table _).mp m
  rw [Tower.leaf] at e
  refine ⟨w,(star_mem ..).mpr ⟨g.all _,?_⟩,rfl⟩
  have z := g.tower.table.vertex (e.trans h.symm)
  rcases w with ⟨w,b⟩
  cases b <;> simp [site] at z <;> simp [meets,z]

end Base

end Reach.Rails
