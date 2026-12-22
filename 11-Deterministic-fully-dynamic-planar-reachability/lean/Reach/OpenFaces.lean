module
public import Reach.InsertedRays

@[expose] public section

/-! Combine the changed map with all untouched components. Each old successor either stays or becomes a new dart. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
variable {A B : Type} {s : Rig A} {p : A → Fin n} {r : Key n → Key n}
variable {u v e : Key n}

def endpoints (X : Graph n) (x y : Fin n) := either (part X x) (part X y)

theorem at_both (w : Path (ground X) x y) :
    endpoints X x y = part X x := by
  funext i j; unfold endpoints either
  rw [part_eq w]; simp

theorem at_isolated (m : ¬used X x) : part X x = fun _ _ => False := by
  funext i j; apply propext
  apply iff_false_intro
  intro e
  exact m (out_walk (ground_both X) (x:=i) ⟨j,e.2.2⟩ ((ground_both X).rev e.1))

theorem at_right_empty (m : ¬used X y) : endpoints X x y = part X x := by
  funext i j; unfold endpoints either
  rw [at_isolated m]; simp

theorem join_far (a : Layout X) (m : live X e) (h : ¬near X x y e.1)
    (f : u.1 = x) (g : v.1 = y) : a.r e = joinAt x y u v a.r e := by
  have w := (a.top.next m).2
  have z : e.1 ≠ x := by intro t; rw [t] at h; exact h (.inl .nil)
  have p : e.1 ≠ y := by intro t; rw [t] at h; exact h (.inr .nil)
  have ni : e ≠ (x,y) := fun k => z (congrArg Prod.fst k)
  have nj : e ≠ (y,x) := fun k => p (congrArg Prod.fst k)
  have le : a.r e ≠ u := fun k => z (w.symm.trans ((congrArg Prod.fst k).trans f))
  have re : a.r e ≠ v := fun k => p (w.symm.trans ((congrArg Prod.fst k).trans g))
  have no : a.r e ≠ (x,y) := fun k => z (w.symm.trans (congrArg Prod.fst k))
  have nt : a.r e ≠ (y,x) := fun k => p (w.symm.trans (congrArg Prod.fst k))
  rw [joinAt,fixNew,ite_eq_right (fun t => t.elim ni nj),trade_else le no,trade_else re nt]

namespace Gains
variable (q : Gains X Y x y)
include q

theorem swap : Gains X Y y x :=
  ⟨fun e => q.fresh (ground_both X e),ground_both Y q.added,q.more,
    fun _ m => (q.just _ m).imp id Or.symm,q.flag⟩

theorem missing : Missing (ground X) x y :=
  ⟨q.added.1,q.fresh,q.swap.fresh⟩

theorem miss_part : Missing (endpoints X x y) x y :=
  ⟨q.added.1,fun t => q.fresh (t.elim (fun h => h.2.2) (fun h => h.2.2)),
    fun t => q.swap.fresh (t.elim (fun h => h.2.2) (fun h => h.2.2))⟩

theorem part_after : part Y x = attach (endpoints X x y) x y := by
  funext i j; apply propext
  constructor
  · intro e
    have path := q.here.mp e.1
    rcases q.just (i,j) e.2.2 with m|m|m
    · left
      rcases path with t|t
      · have p := (ground_both X).rev t
        exact .inl ⟨p,p.step m,m⟩
      have p := (ground_both X).rev t
      exact .inr ⟨p,p.step m,m⟩
    · exact .inr (.inl ⟨congrArg Prod.fst m,congrArg Prod.snd m⟩)
    exact .inr (.inr ⟨congrArg Prod.fst m,congrArg Prod.snd m⟩)
  rintro ((m|m)|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact q.sub_part x _ _ m
  · rw [part_eq (Path.edge q.added)]
    exact q.sub_part _ _ _ m
  · exact part_step q.added
  exact ⟨.edge q.added,.nil,ground_both Y q.added⟩

theorem integrate (a : Layout X) (f : u.1 = x) (g : v.1 = y)
    (w : ∃ d : Drawing (part Y x), agrees d (joinAt x y u v a.r)) :
    valid Y (joinAt x y u v a.r) := by
  apply checked_part x w
  intro z h k
  have p := mt q.here.mpr k
  rw [←q.far_eq p]
  obtain ⟨d,m⟩ := a.top _ (q.down p h)
  exact ⟨d,agree_part m (fun _ b => join_far a b.2.2 (dist_next p b.1) f g)⟩

theorem install_at (a : Layout X) (legal : planar Y) (f : u.1 = x) (g : v.1 = y)
    [Listed A] (b : RayMap s p (attach (endpoints X x y) x y) (joinAt x y u v a.r))
    (i : A) (h : s.flat) :
    ∃ d : Layout Y, d.r = joinAt x y u v a.r ∧ Gain a d x y := by
  rw [←q.part_after] at b
  have t := q.integrate a f g (b.toDrawing i (fun _ e => e.2.2.1 rfl)
    (region_linked (component_region (ground_both Y) x)) h)
  obtain ⟨j,k,l⟩ := keep_addresses a.slots legal
  refine ⟨⟨_,_,t,k⟩,rfl,q,fun _ m => l _ m (q.more _ m),?_⟩
  intro e m
  obtain ⟨h1,h2⟩ := q.missing.spot m
  obtain ⟨h3,h4⟩ := q.missing.spot (a.top.next m).1
  exact joinAt_old q.added.1 h1 h2 h3 h4 u v

end Gains

end Reach.Rotation
