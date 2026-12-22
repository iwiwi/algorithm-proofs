module
public import Reach.ListSelect

@[expose] public section

/-! Construct the layout from tests on original arcs. Repetition of either orientation is allowed. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}

def isBack (A : State) (z : Call) :=
  decide (pre A z.2 < pre A z.1) && !(decide (par A z.1 = z.2))

def isBranch (A : State) (z : Call) :=
  (decide (pre A z.1 < pre A z.2) && decide (par A z.2 = z.1)) || isBack A z

def tableB (A : State) (E : Wave.Arcs) := (E.filter (isBranch A)).map (armData A)
def tableE (A : State) (E : Wave.Arcs) := (E.filter (isBack A)).map (leafData A)

theorem back_iff {A : State} {z : Call} :
    z ∈ E.filter (isBack A) ↔ back A E z.1 z.2 := by
  simp [isBack,back,Wave.arc]

theorem lengthB (A : State) (E : Wave.Arcs) : (tableB A E).length ≤ E.length := by
  rw [tableB,List.length_map]; exact List.length_filter_le ..

theorem lengthE (A : State) (E : Wave.Arcs) : (tableE A E).length ≤ E.length := by
  rw [tableE,List.length_map]; exact List.length_filter_le ..

namespace View
variable {A : State} (g : View A E)
include g

theorem branch_iff {z : Call} : z ∈ E.filter (isBranch A) ↔ branch A E z.1 z.2 := by
  simp only [isBranch,List.mem_filter,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,⟨u,d⟩|k⟩
    · exact .inl ⟨g.source (g.symm h),d,fun e => Nat.ne_of_lt u (congrArg _ e)⟩
    exact .inr (back_iff.mp (List.mem_filter.mpr ⟨h,k⟩))
  rintro (q|q)
  · obtain ⟨_,u,t⟩ := g.parent_edge q
    exact ⟨t,.inl ⟨u,q.2.1⟩⟩
  exact ⟨q.1,.inr (List.mem_filter.mp (back_iff (z:=z) |>.mpr q)).2⟩

theorem arms_mem (w : LR.Arm) : w ∈ tableB A E ↔ ∃ a : Branch A E, armData A a.val = w := by
  rw [tableB,List.mem_map]
  exact ⟨fun ⟨z,h,k⟩ => ⟨⟨z,g.branch_iff.mp h⟩,k⟩,
    fun ⟨a,k⟩ => ⟨a.val,g.branch_iff.mpr a.property,k⟩⟩

omit g in
theorem leaves_mem (w : LR.Leaf) : w ∈ tableE A E ↔ ∃ e : Back A E, leafData A e.val = w := by
  rw [tableE,List.mem_map]
  exact ⟨fun ⟨z,h,k⟩ => ⟨⟨z,back_iff.mp h⟩,k⟩,
    fun ⟨a,k⟩ => ⟨a.val,back_iff.mpr a.property,k⟩⟩

def layout (g : View A E) : LR.Layout g.family where
  bs := tableB A E
  es := tableE A E
  arm a := armData A a.val
  leaf e := leafData A e.val
  listed := g.arms_mem
  leaves := leaves_mem
  distinct _ _ h := Subtype.ext (Prod.ext (pair_inj h).1 (pair_inj h).2)
  unique _ _ h := Subtype.ext (Prod.ext (pair_inj h).1 (pair_inj h).2)
  groups a b := ⟨g.distinct (g.from_arm a) (g.from_arm b),fun h => congrArg (pre A) h⟩
  height _ := rfl
  level _ := rfl
  inside a e := by rw [LR.holds,←and_assoc,g.interval]; rfl

end View

end Reach.DF
