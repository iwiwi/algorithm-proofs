module
public import Reach.FromInput

@[expose] public section

/-! A coordinate presentation of a dart map. It can also describe two disjoint components before adding a bridge. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}

variable {A B : Type} {s : Rig A} {p : A → Fin n} {r : Key n → Key n}

def seen (s : Rig A) (p : A → Fin n) (i : A) : Key n := (p i,p (s.t i))

structure RayMap (s : Rig A) (p : A → Fin n) (G : Graph n) (r : Key n → Key n) : Prop where
  star : locates s p
  one : Inject (seen s p)
  hits : ∀ e, ran (seen s p) e ↔ active G e
  order : ∀ i, seen s p (s.r i) = r (seen s p i)

theorem as_rays (d : Drawing G) (w : agrees d r) : RayMap d.s d.p G r :=
  ⟨d.spot,ray_inj d,ray_image d,w⟩

theorem RayMap.edge (q : RayMap s p G r) (i) : G (p i) (p (s.t i)) :=
  (q.hits _).mp ⟨i,rfl⟩

theorem RayMap.toDrawing [Listed A] (q : RayMap s p G r) (x : A)
    (k : clean G) (l : linked G) (m : s.flat) : ∃ d : Drawing G, agrees d r := by
  have diff (i) : p i ≠ p (s.t i) := end_ne k (q.edge i)
  have j (u v) : G u v ↔ ink s p u v := by
    constructor
    · intro f
      obtain ⟨y,t⟩ := (q.hits (u,v)).mpr f
      exact ⟨y,fun g => diff y (congrArg p g.symm),congrArg Prod.fst t,congrArg Prod.snd t⟩
    rintro ⟨i,_,rfl,rfl⟩; exact q.edge i
  have solid := linked_solid q.star (fun _ _ => (j _ _).mp)
    (fun z => ⟨_,q.edge z⟩) l
  exact ⟨⟨A,⟨x⟩,s,p,q.star,j,diff,fun _ _ t u => q.one (Prod.ext t u),solid,m⟩,q.order⟩

def either (G H : Graph n) : Graph n := fun x y => G x y ∨ H x y

theorem RayMap.union {d : Rig B} {q : B → Fin n} (l : RayMap s p G r)
    (v : RayMap d q H r) (sep : ∀ i j, p i ≠ q j) :
    RayMap (s.union d) (Sum.elim p q) (either G H) r := by
  constructor
  · intro x y
    rw [star_union l.star v.star]
    cases x <;> cases y <;> simp <;> grind
  · rintro (x|x) (y|y) e
    · exact congrArg _ (l.one e)
    · exact (sep _ _ (congrArg Prod.fst e)).elim
    · exact (sep _ _ (congrArg Prod.fst e.symm)).elim
    exact congrArg _ (v.one e)
  · intro e
    change _ ↔ active G e ∨ active H e
    rw [←l.hits,←v.hits]
    constructor
    · rintro ⟨x|y,t⟩
      · exact .inl ⟨x,t⟩
      exact .inr ⟨y,t⟩
    rintro (⟨x,h⟩|⟨y,h⟩)
    · exact ⟨.inl x,h⟩
    exact ⟨.inr y,h⟩
  rintro (x|y)
  · exact l.order _
  exact v.order _

theorem checked_part {r : Key n → Key n} (i : Fin n)
    (w : ∃ d : Drawing (part X i), agrees d r)
    (other : ∀ z, used X z → ¬Path (ground X) i z → ∃ d : Drawing (part X z), agrees d r) :
    valid X r := by
  intro z q
  by_cases e : Path (ground X) i z
  · rw [←part_eq e]
    exact w
  exact other z q e

end Reach.Rotation
