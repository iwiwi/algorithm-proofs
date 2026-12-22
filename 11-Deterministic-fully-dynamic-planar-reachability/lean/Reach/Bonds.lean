module
public import Reach.Initial

@[expose] public section

/-! The portal connectivity argument. The only plane inputs are
(1) a dual bond is connected on the primal side and
(2) on a subcubic vertex, high faces of incident crossing edges coincide
or are adjacent. All other hypotheses describe a dual graph and BFS. -/
namespace Reach.Portal

variable {V E : Type} {D : Rel V} {d : V → Nat} {r x y z : V} {h : Nat}

def Undir (D : Rel V) := ∀ a b, D a b → D b a

theorem back {a b : V} (sym : Undir D) (p : Path D a b) : Path D b a := by
  induction p with
  | nil => exact .nil
  | step _ e ih => exact (Path.edge (sym _ _ e)).trans ih

def withinSet (D : Rel V) (S : PredV V) :=
  fun a b => D a b ∧ S a ∧ S b

def Connected (D : Rel V) (S : PredV V) : Prop :=
  ∀ a b, S a → S b → Path (withinSet D S) a b

theorem star_connected {S : PredV V} (sym : Undir D)
    (reach : ∀ a, S a → Path (withinSet D S) x a) : Connected D S := by
  have rev : Undir (withinSet D S) :=
    fun _ _ e => ⟨sym _ _ e.1,e.2.2,e.2.1⟩
  exact fun a b p q => (back rev (reach a p)).trans (reach b q)

theorem inside_connected (sym : Undir D) (x : V) (h : Nat) :
    Connected D (upper D d h x) := by
  apply star_connected (x := x) sym
  rintro a ⟨hx,p⟩
  induction p with
  | nil => exact .nil
  | @step u v r e ih =>
    exact ih.step ⟨e.1,⟨hx,r⟩,⟨hx,r.step e⟩⟩

theorem outside_connected (sym : Undir D) (lev : Levels D r d) (x : V) (h : Nat) :
    Connected D (fun v => ¬upper D d h x v) := by
  apply star_connected (x := r) sym
  have aux : ∀ n y, d y = n → ¬upper D d h x y →
      Path (withinSet D (fun v => ¬upper D d h x v)) r y := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro y dy ny
      by_cases root : y = r
      · rw [root]; exact .nil
      obtain ⟨w,e,dw⟩ := lev.prior y root
      have nw : ¬upper D d h x w := by
        intro u
        have := upper_level u
        exact ny ⟨u.1,u.2.step ⟨sym _ _ e,by omega⟩⟩
      exact (ih (d w) (by omega) w rfl nw).step ⟨sym _ _ e,nw,ny⟩
  exact fun y => aux _ y rfl

/-- Crossing witnesses remember both the edge and its high-side face.
The adjacency of witnesses only means primal incidence. -/
def Crosses (endpts : E → Rel V) (S : PredV V) (a : E × V) :=
  S a.2 ∧ ∃ w, endpts a.1 a.2 w ∧ ¬S w

def Touch (contact : Rel E) : Rel (E × V) := fun a b => contact a.1 b.1

structure BondInput (D : Rel V) (endpts : E → Rel V) (contact : Rel E) : Prop where
  edge : ∀ a b, D a b ↔ ∃ e, endpts e a b
  bond : ∀ S, Connected D S → Connected D (fun x => ¬ S x) →
    Connected (Touch contact) (Crosses endpts S)
  corner : ∀ S a b, Crosses endpts S a → Crosses endpts S b →
    Touch contact a b → a.2 = b.2 ∨ D a.2 b.2

variable {endpts : E → Rel V} {contact : Rel E}

theorem touches_level (plane : BondInput D endpts contact)
    (lev : Levels D r d) {a : E × V} (cross : Crosses endpts (upper D d h x) a) :
    d a.2 = h := by
  obtain ⟨ha,b,e,nb⟩ := cross
  have low := upper_level ha
  have ab : D a.2 b := (plane.edge _ _).mpr ⟨_,e⟩
  have lip := lev.lip _ _ ab
  have lt : d b < h := Nat.lt_of_not_ge (fun g => nb ⟨ha.1,ha.2.step ⟨ab,g⟩⟩)
  omega

theorem cross_of_level (plane : BondInput D endpts contact)
    (lev : Levels D r d) (pos : 0 < h)
    (sy : upper D d h x y) (dy : d y = h) :
    ∃ e, Crosses endpts (upper D d h x) (e,y) := by
  have ne : y ≠ r := by
    intro eq
    have hy := (congrArg d eq).trans lev.root
    omega
  obtain ⟨w,e,dw⟩ := lev.prior y ne
  obtain ⟨i,hi⟩ := (plane.edge _ _).mp e
  exact ⟨i,sy,w,hi,fun k => by have := upper_level k; omega⟩

/-- Identification follows from joining equal-level neighbors, so one
scan of the dual suffices. No connectivity oracle per threshold is needed. -/
theorem identification (plane : BondInput D endpts contact) (sym : Undir D)
    (lev : Levels D r d) {f : V → V}
    (same : ∀ u v, D u v → d u = h → d v = h → f u = f v)
    (sy : upper D d h x y) (sz : upper D d h x z)
    (dy : d y = h) (dz : d z = h) : f y = f z := by
  by_cases zero : h = 0
  · rw [lev.noOther _ (dy.trans zero),lev.noOther _ (dz.trans zero)]
  obtain ⟨i,ci⟩ := cross_of_level plane lev (by omega) sy dy
  obtain ⟨j,cj⟩ := cross_of_level plane lev (by omega) sz dz
  have paths := plane.bond (upper D d h x) (inside_connected sym _ _)
    (outside_connected sym lev _ _)
  have step (a b : E × V)
      (k : withinSet (Touch contact) (Crosses endpts (upper D d h x)) a b) : f a.2 = f b.2 := by
    rcases plane.corner _ _ _ k.2.1 k.2.2 k.1 with eq|e
    · rw [eq]
    · exact same _ _ e (touches_level plane lev k.2.1) (touches_level plane lev k.2.2)
  have all (a : E × V) (p : Path (withinSet (Touch contact) (Crosses endpts (upper D d h x)))
        (i,y) a) : f y = f a.2 := by
    induction p with
    | nil => rfl
    | step _ e ih => exact ih.trans (step _ _ e)
  exact all _ (paths _ _ ci cj)

end Reach.Portal
