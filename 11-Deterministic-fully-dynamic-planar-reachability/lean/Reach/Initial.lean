module
public import Reach.Portal

@[expose] public section

/-! Initialization of the tree from a breadth-first level function.
The plane input to the layer argument is captured in Setup.identify. -/
namespace Reach.Portal
variable {V : Type} {D : Rel V} {r : V} {d : V → Nat} {f : V → V} {R : Nat}

structure Levels (D : Rel V) (r : V) (d : V → Nat) : Prop where
  root : d r = 0
  noOther : ∀ x, d x = 0 → x = r
  prior : ∀ x, x ≠ r → ∃ y, D x y ∧ d y + 1 = d x
  lip : ∀ x y, D x y → d x ≤ d y + 1

def upper (D : Rel V) (d : V → Nat) (h : Nat) (x y : V) :=
  h ≤ d x ∧ Path (fun v w => D v w ∧ h ≤ d w) x y

theorem upper_level {h : Nat} {x y : V} (a : upper D d h x y) : h ≤ d y := by
  obtain ⟨l,r⟩ := a
  cases r with
  | nil => exact l
  | step _ e => exact e.2

theorem prior_span (lev : Levels D r d) (x : V) (h : Nat) (l : h ≤ d x) :
    ∃ y, upper D d h x y ∧ d y = h := by
  have aux : ∀ m, ∀ y, upper D d h x y → d y = m →
      ∃ w, upper D d h x w ∧ d w = h := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro y path my
      by_cases eq : d y = h
      · exact ⟨y,path,eq⟩
      have := upper_level path
      have ne : y ≠ r := by
        intro g
        have hh : d y = 0 := by rw [g,lev.root]
        omega
      obtain ⟨z,e,dz⟩ := lev.prior y ne
      exact ih (d z) (by omega) z ⟨l,path.2.step ⟨e,by omega⟩⟩ rfl
  exact aux _ x ⟨l,.nil⟩ rfl

/-- The equivalence map of an initial portal forest. At every selected
level all the level vertices in an upper component have one image. -/
structure Setup (D : Rel V) (d : V → Nat) (f : V → V) (R : Nat) : Prop where
  fixed : ∀ x, f (f x) = f x
  level : ∀ x, d (f x) = d x
  fiber : ∀ x y, f x = f y → Path (fun u v => D u v ∧ f u = f v) x y
  identify : ∀ x, ∃ h, h ≤ d x ∧ d x < h + R ∧
    ∀ y z, upper D d h x y → upper D d h x z →
      d y = h → d z = h → f y = f z

def Guards (D : Rel V) (d : V → Nat) (f : V → V) (R : Nat) : Prop :=
  ∀ x y, D x y → ∃ h S p, Layer D d f h S p ∧ S x ∧ S y ∧ d x ≤ h+R ∧ d y ≤ h+R

theorem guards (sym : ∀ u v, D u v → D v u)
    (lev : Levels D r d) (start : Setup D d f R) : Guards D d f R := by
  have ordered (x y) (e : D x y) (le : d x ≤ d y) :
      ∃ h S p, Layer D d f h S p ∧ S x ∧ S y ∧ d x ≤ h+R ∧ d y ≤ h+R := by
    obtain ⟨h,l,u,ident⟩ := start.identify x
    obtain ⟨p,near,depth⟩ := prior_span lev x h l
    have lip := lev.lip y x (sym _ _ e)
    refine ⟨h,upper D d h x,p,?_,⟨l,.nil⟩,⟨l,.edge ⟨e,by omega⟩⟩,by omega,by omega⟩
    refine ⟨fun _ z => upper_level z,fun a b t => ident a p b near t depth,?_⟩
    intro a b path da edge
    have := lev.lip _ _ edge
    exact ⟨l,path.2.step ⟨edge,by omega⟩⟩
  intro x y e
  by_cases h : d x ≤ d y
  · exact ordered x y e h
  obtain ⟨k,S,p,b,l,u,a,c⟩ := ordered y x (sym _ _ e) (by omega)
  exact ⟨k,S,p,b,u,l,c,a⟩

theorem initial (lev : Levels D r d) (start : Setup D d f R) :
    ∃ A, Quotient D A (fun x => f x = x) d f r := by
  classical
  let parent (x : V) := if ex : ∃ y, D x y ∧ d y + 1 = d x then
      Classical.choose ex else r
  have parent_ok (x : V) (nr : x ≠ r) :
      D x (parent x) ∧ d (parent x) + 1 = d x := by
    unfold parent
    rw [dite_eq_left (lev.prior x nr)]
    exact Classical.choose_spec (lev.prior x nr)
  let A : Rel V := fun x y => f y = y ∧ y ≠ r ∧ x = f (parent y)
  have strict (x y) (e : A x y) : d x < d y := by
    obtain ⟨_,nr,rfl⟩ := e
    rw [start.level]
    have := (parent_ok y nr).2
    omega
  have spans : ∀ k, ∀ x, d x = k → f x = x → Path A r x := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro x size a
      by_cases eq : x = r
      · rw [eq]
        exact .nil
      have e : A (f (parent x)) x := ⟨a,eq,rfl⟩
      have := strict _ _ e
      exact (ih _ (by rw [←size]; exact this) _ rfl (start.fixed _)).step e
  refine ⟨A,?_,start.fixed,fun _ eq => eq,fun x => Nat.le_of_eq (start.level x),
          start.fiber,?_⟩
  · refine ⟨lev.noOther _ ((start.level _).trans lev.root),lev.root,?_,strict,
            fun _ _ _ a b => a.2.2.trans b.2.2.symm,fun x h => spans _ x rfl h⟩
    rintro x y ⟨fy,_,rfl⟩
    exact ⟨start.fixed _,fy⟩
  · rintro x y ⟨fy,nr,rfl⟩
    exact ⟨parent y,y,(parent_ok _ nr).1,rfl,fy⟩

end Reach.Portal
