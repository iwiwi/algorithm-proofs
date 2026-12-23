module
public import Two.Frontier.RoutePart

@[expose] public section
namespace Two.Machine
open Cell Orchard

/-- Reading one changed version before allocating marks. Recurse on
both sides exactly while a proper descendant contains the changed
address. At most one child can continue. -/
def route (a : Walk) : Orchard → List RoutePart
  | leaf d t => [⟨a,leaf d t⟩]
  | node d l r => if a.w.hit then route (a.kid true) r ++ route (a.kid false) l
      else [⟨a,node d l r⟩]

def routeCost (a : Walk) := 1+2*(a.w.n*a.src.h)

structure Routed (a : Walk) (l : List RoutePart) : Prop where
  jobs : l.flatMap RoutePart.jobs=a.dst.jobs
  length : l.length≤a.w.n*a.src.h+1
  safe : ∀ r ∈ l, r.Good a.src.P a.src.H

variable {a : Walk} {f : Orchard}

theorem route_stop (u : a.Valid f) (e : ¬(a.w.hit ∧ 0<a.src.h)) :
    route a f=[⟨a,f⟩] := by
  cases f with
  | leaf => rfl
  | node x l r =>
    have p : 0<a.src.h := u.good.2.1
    rw [route,ite_eq_right (show ¬a.w.hit from fun h => e ⟨h,p⟩)]

theorem route_down (u : a.Valid f) (e : a.w.hit ∧ 0<a.src.h) :
    route a f=route (a.kid true) (f.kid true) ++ route (a.kid false) (f.kid false) := by
  conv => lhs; arg 2; rw [u.good.branch e.2]
  rw [route,ite_eq_left e.1]

theorem route_size (a : Walk) (u : a.w.hit ∧ 0<a.src.h) :
    (a.kid false).w.n*(a.kid false).src.h+(a.kid true).w.n*(a.kid true).src.h+1 =
      a.w.n*a.src.h := by
  change (a.w.kid false).n*(a.src.h-1)+(a.w.kid true).n*(a.src.h-1)+1=_
  rw [←Nat.add_mul,Motion.points u.2,Motion.n,ite_eq_left u.1,Nat.one_mul,Nat.one_mul]
  omega

theorem routed {a : Walk} {f : Orchard} (v : a.Valid f) : Routed a (route a f) := by
  by_cases h : a.w.hit ∧ 0<a.src.h
  · have y := routed (v.kid h.2 true)
    have x := routed (v.kid h.2 false)
    rw [route_down v h]
    constructor
    · rw [List.flatMap_append,x.jobs,y.jobs,Zone.split (show 0<a.dst.h from h.2)]; rfl
    · rw [List.length_append]; have := x.length; have := y.length; have := route_size a h; omega
    intro t m
    rcases List.mem_append.mp m with g|g
    · exact y.safe t g
    exact x.safe t g
  rw [route_stop v h]
  refine ⟨by simp [RoutePart.jobs],by simp,?_⟩
  intro t m
  rw [List.mem_singleton.mp m]
  exact ⟨v,rfl,rfl,fun e => Nat.eq_zero_of_not_pos (fun u => h ⟨e,u⟩)⟩
termination_by a.src.h
decreasing_by
  all_goals exact Nat.sub_lt h.2 (by decide : 0<1)

theorem Routed.bound {l : List RoutePart} (v : Routed a l) :
    l.length ≤ a.src.h+1 :=
  Nat.le_trans v.length (Nat.add_le_add_right
    (Nat.le_trans (Nat.mul_le_mul_right _ (Motion.bound _)) (Nat.le_of_eq (Nat.one_mul _))) _)

theorem route_charge (a : Walk) (h : a.w.hit ∧ 0<a.src.h) :
    1 + routeCost (a.kid false) + routeCost (a.kid true) ≤ routeCost a := by
  have := route_size a h
  unfold routeCost
  omega

end Two.Machine
