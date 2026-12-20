module

public import Interval.FinishOrder

@[expose] public section

/-!
In a region with lower separator z, every live finish token is either
z or a separator stored in the region. This holds in the presence
of repeated separators. It forces at most one live job at a gap.
-/
namespace Interval.Direct
open OrderedKeys (Token Tree finish)

variable {τ : Domain}

abbrev Fence (τ : Domain) := Option (Token τ)

def bound : Fence τ → Point τ
  | none => .bot
  | some x => .center x.time

def Above (z : Fence τ) (y : Token τ) := ∀ x, z = some x → x ≤ y

def Occupies (z : Fence τ) (t : Tree τ) (j : Job τ.T) :=
  z = some (finish j) ∨ finish j ∈ t.elements

structure Axis (X : Times τ) (z : Fence τ) (t : Tree τ) : Prop where
  point : (bound z).Ok X
  order : t.ordered
  inside : ∀ x ∈ t.elements, x.time ∈ X ∧ Above z x

structure Region (X : Times τ) (z : Fence τ) (t : Tree τ) (p : Pool τ.T) : Prop where
  axis : Axis X z t
  seen : Seen X p
  order : InOrder p
  inTree : ∀ j ∈ p, Occupies z t j

variable {X : Times τ} {z : Fence τ} {t l r : Tree τ} {x : Token τ} {m : Nat}
  {p q : Pool τ.T} {i : Job τ.T}

theorem Axis.left (a : Axis X z (.node m x l r)) : Axis X z l :=
  ⟨a.point, (Tree.ordered_node.mp a.order).1,
    fun _ hy => a.inside _ (List.mem_append.mpr (.inl hy))⟩

theorem Axis.center (a : Axis X z (.node m x l r)) : x.time ∈ X ∧ Above z x :=
  a.inside _ (List.mem_append.mpr (.inr (List.mem_cons_self ..)))

theorem Axis.right (a : Axis X z (.node m x l r)) : Axis X (some x) r := by
  have o := Tree.ordered_node.mp a.order
  refine ⟨⟨a.center.1,by decide⟩, o.2.1, ?_⟩
  intro y hy
  refine ⟨(a.inside _ (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hy)))).1, ?_⟩
  rintro v eq
  cases eq
  exact o.2.2.2 y hy

theorem fence_le (h : (bound z).Ok X) (a : Above z x) :
    (bound z).val X ≤ (bound (some x)).val X := by
  cases z with
  | none => exact Nat.zero_le _
  | some v => exact coord_le h.1 (time_le (a _ rfl))

theorem Axis.le (a : Axis X z (.node m x l r)) :
    (bound z).val X ≤ coord X x.time := fence_le a.point a.center.2

theorem Region.left (h : Region X z (.node m x l r) p) : Region X z l (lower x p) := by
  refine ⟨h.axis.left, fun j hj => h.seen _ (mem_lower.mp hj).1,
    h.order.filter _, ?_⟩
  intro j hj
  obtain ⟨mem, lt⟩ := mem_lower.mp hj
  exact (h.inTree _ mem).imp_right fun hit => h.axis.order.lower hit lt

theorem Region.right (h : Region X z (.node m x l r) p) :
    Region X (some x) r (upper x p) := by
  refine ⟨h.axis.right, fun j hj => h.seen _ (mem_upper.mp hj).1,
    h.order.filter _, ?_⟩
  intro j hj
  obtain ⟨mem, le⟩ := mem_upper.mp hj
  rcases Token.case_le le with lt | eq
  · rcases h.inTree _ mem with floor | hit
    · exact False.elim (h.axis.center.2 _ floor lt)
    · exact .inr (h.axis.order.upper hit lt)
  · exact .inl (congrArg some eq)

theorem Region.single (h : Region X z .empty p) (mem : i ∈ p) : p = [i] := by
  have same : ∀ j ∈ p, z = some (finish j) :=
    fun j hj => (h.inTree _ hj).resolve_right (by simp [Tree.elements])
  cases p with
  | nil => contradiction
  | cons j js =>
    cases js with
    | nil => simp at mem; rw [mem]
    | cons k ks =>
      have eq := Option.some.inj ((same j (by simp)).symm.trans (same k (by simp)))
      have lt := (List.pairwise_cons.mp h.order).1 k (by simp)
      rw [eq] at lt
      exact False.elim (Token.irrefl _ lt)

theorem Region.starts (h : Region X z t p) : Starts (bound z |>.val X) (image X p) := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  rw [(h.seen _ hj).coords.2]
  rcases h.inTree j hj with eq | m
  · rw [eq]; exact Nat.le_refl _
  exact fence_le h.axis.point (h.axis.inside _ m).2

theorem Region.ends (h : Region X z t p) (x : Token τ) :
    Ends (coord X x.time) (image X (lower x p)) := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  obtain ⟨mem, lt⟩ := mem_lower.mp hj
  rw [(h.seen _ mem).coords.2]
  exact coord_le (h.seen _ mem).2 (time_le (Token.weak lt))

theorem Region.sorted (h : Region X z t p) : Sorted (image X p) := h.order.sorted h.seen

theorem Region.regular (h : Region X z t p) :
    Regular (scan (image X p)) ((bound z).val X) := regular_scan h.sorted h.starts

theorem Region.sub (h : Region X z t p) (s : q.Sublist p) : Region X z t q :=
  ⟨h.axis, fun _ m => h.seen _ (s.subset m), h.order.sublist s,
    fun _ m => h.inTree _ (s.subset m)⟩

theorem Region.older (h : Region X z t p) (f : Fresh) :
    Region X z t (older X f p) := h.sub List.filter_sublist

theorem Region.remove (h : Region X z t p) (e : Excise p i q) : Region X z t q := by
  obtain ⟨u, v, rfl, rfl⟩ := e
  exact h.sub ((List.Sublist.refl u).append (.cons _ (.refl v)))

theorem excise_mem (e : Excise p i q) : i ∈ p := by
  obtain ⟨u, v, rfl, _⟩ := e; simp

theorem excise_pass (e : Excise p i q) {g : Job τ.T → Bool} (ok : g i = true) :
    Excise (p.filter g) i (q.filter g) := by
  obtain ⟨u, v, rfl, rfl⟩ := e
  exact ⟨u.filter g,v.filter g,by simp [ok],by simp⟩

theorem excise_skip (e : Excise p i q) {g : Job τ.T → Bool} (no : g i = false) :
    p.filter g = q.filter g := by
  obtain ⟨u,v,rfl,rfl⟩ := e; simp [no]

theorem excise_left (e : Excise p i q) (lt : leftOf x i = true) :
    Excise (lower x p) i (lower x q) ∧ upper x p = upper x q :=
  ⟨excise_pass e lt, excise_skip e (g := fun j => !leftOf x j) (by simp [lt])⟩

theorem excise_right (e : Excise p i q) (lt : ¬leftOf x i = true) :
    lower x p = lower x q ∧ Excise (upper x p) i (upper x q) :=
  ⟨excise_skip e (g := leftOf x) (by simp [lt]),
    excise_pass e (g := fun j => !leftOf x j) (by simp [lt])⟩

end Interval.Direct
