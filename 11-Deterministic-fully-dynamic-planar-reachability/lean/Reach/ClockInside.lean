module
public import Reach.ClockSlots

@[expose] public section

/-! Translate numerical containment of either event of a child to containment of its parent or itself. Strictness distinguishes the two. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

variable {B : State} {H : Wave.Arcs} {p : Nat}

namespace Forest
variable (d : Forest B H)
include d

theorem finish_lt (m : anc B x y) (n : x≠y) : post B y < post B x := by
  have h := d.before m n
  have p := m.lt
  have a := (d.bounds m.last).2.1
  have k := d.compare m.first m.last
  unfold separate sits at k; grind

theorem post_diff (u : has B x) (v : has B y) (m : post B x = post B y) : x=y := by
  have h := (d.bounds u).2.1
  have k := (d.bounds v).2.1
  have t := d.compare u v
  unfold separate sits at t; grind

theorem through_end (u : has B x) (v : has B y) :
    anc B x y ↔ pre B x < post B y ∧ post B y ≤ post B x := by
  constructor
  · intro h
    exact ⟨Nat.lt_of_le_of_lt h.le (d.bounds v).2.1,d.end_le h⟩
  rintro ⟨a,b⟩
  have h := (d.bounds u).2.1
  have k := (d.bounds v).2.1
  have t := d.compare u v
  refine ⟨u,v,?_,by omega⟩
  unfold separate sits at t; grind

theorem moment_iff (u : has B x) (v : has B y) (b : Bool) :
    pre B x ≤ moment B b y ∧ moment B b y ≤ post B x ↔ anc B x y := by
  cases b
  · rw [d.through_end u v]
    have h := d.no_end u v; simp [moment]; omega
  simp only [moment,ite_true]
  have h := d.no_end v u
  exact ⟨fun t => ⟨u,v,t.1,by omega⟩,fun t => ⟨t.le,Nat.le_of_lt t.lt⟩⟩

theorem strict_iff (u : has B x) (v : child B p y) (b : Bool) :
    pre B x < moment B b y ∧ moment B b y < post B x ↔ anc B x p := by
  constructor
  · intro t
    have m := (d.moment_iff u v.1 b).mp ⟨Nat.le_of_lt t.1,Nat.le_of_lt t.2⟩
    have n : x ≠ y := by rintro rfl; cases b <;> simp [moment] at t
    have h := (d.climb m n).1
    rwa [v.2.1] at h
  intro h
  have t := (d.parent_edge v).1
  have m := d.trans h t
  have n : x≠y := by
    rintro rfl
    exact v.2.2 (d.antisymm t h)
  have a := d.before m n
  have c := d.finish_lt m n
  have := (d.bounds v.1).2.1
  cases b <;> simp [moment] <;> omega

theorem slot_child (u : has B x) (v : child B p y) :
    DF.first B x < DF.first B y ∧ DF.first B y ≤ last B x ↔ anc B x p := by
  rw [Slots.first_lt,DF.first,Slots.limit_end (Nat.le_refl _) (Nat.zero_lt_succ _)]
  exact d.strict_iff u v true

theorem slot_parent (u : has B x) (v : has B y) :
    DF.first B x < last B y ∧ last B y ≤ last B x ↔ anc B x y := by
  rw [Slots.last_le,last,Slots.limit (Nat.zero_le _)]
  exact (d.through_end u v).symm

theorem slot_insert (u : has B x) (v : child B p y) (b : Bool) (l : pre B z < B.2) :
    DF.first B x < insert B b y z ∧ insert B b y z ≤ last B x ↔ anc B x p := by
  rw [insert,Slots.limit Slots.bias_cap,Slots.limit_end Slots.bias_cap (Slots.bias_pos l)]
  exact d.strict_iff u v b

end Forest

end Reach.DF
