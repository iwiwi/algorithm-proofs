module
public import Reach.InsertStep

@[expose] public section

/-! Restrict a planar map to whole components. Euler counts split
even when one of the two sides has no active edge. -/
namespace Reach.Wagner
open Flux Tape
variable {X Y : Type} {P : PredV X} {s : Rig X}

def compl (P : PredV X) := fun x => ¬P x

theorem parts_partition [Listed X] (f : X → Y) (P : PredV X)
    (ok : ∀ x y, f x = f y → P x → P y) :
    parts f = parts (fun x : Subtype P => f x.val) +
      parts (fun x : Subtype (compl P) => f x.val) := by
  rw [←parts_sum]
  apply parts_transfer (Sum.elim Subtype.val Subtype.val)
  · rintro (x|x) (y|y) <;> simp
    · intro e; exact y.property (ok _ _ e x.property)
    intro e; exact x.property (ok _ _ e.symm y.property)
  intro x
  by_cases m : P x
  · exact ⟨.inl ⟨x,m⟩,rfl⟩
  exact ⟨.inr ⟨x,m⟩,rfl⟩

theorem size_subtype [Listed X] (A P : PredV X) :
    size (fun x => P x ∧ A x) = size (fun x : Subtype P => A x.val) := by
  obtain ⟨l,k⟩ := listing (fun x : Subtype P => A x.val)
  exact size_inject k Subtype.val (fun _ _ _ _ e => Subtype.ext e) (fun y =>
    ⟨fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩,fun ⟨x,t,e⟩ => e ▸ And.intro x.property t⟩)

theorem size_partition [Listed X] (A P : PredV X) :
    size A = size (fun x : Subtype P => A x.val) +
      size (fun x : Subtype (compl P) => A x.val) := by
  rw [←size_subtype,←size_subtype,←size_union (fun _ t u => u.1 t.1)]
  exact size_ext (fun x => by unfold compl; grind)

def segregated (s : Rig X) (P : PredV X) :=
  ∀ ⦃x y⦄, s.group x y → P x → P y

theorem segregated.other [Listed X] (h : segregated s P) : segregated s (compl P) :=
  fun {_ _} t m n => m (h (s.back t) n)

def narrow (s : Rig X) (P : PredV X) (h : segregated s P) : Rig (Subtype P) where
  r := fun x => ⟨s.r x.val,h (s.walk_r _) x.property⟩
  t := fun x => ⟨s.t x.val,h (s.walk_t _) x.property⟩
  perm := fun {_ _} e => Subtype.ext (s.perm (congrArg Subtype.val e))
  inv := fun x => Subtype.ext (s.inv x.val)

theorem keep_path {G : Rel X} {H : Rel (Subtype P)}
    (closed : ∀ x y, G x y → P x → P y)
    (eq : ∀ x y, H x y ↔ G x.val y.val) (x y : Subtype P) :
    Path H x y ↔ Path G x.val y.val := by
  constructor
  · intro t
    induction t with
    | nil => exact .nil
    | step _ e ih => exact ih.step ((eq _ _).mp e)
  intro w
  suffices ∀ z, Path G x.val z → ∀ m, Path H x ⟨z,m⟩ from this _ w _
  intro z t
  have hit {u} (k : Path G x.val u) : P u := by
    induction k with
    | nil => exact x.property
    | step _ e ih => exact closed _ _ e ih
  induction t with
  | nil => exact fun _ => .nil
  | step t e ih => exact fun _ => (ih (hit t)).step ((eq _ _).mpr e)

theorem narrow_r (h : segregated s P) (x y) :
    Orbit (narrow s P h).r x y ↔ Orbit s.r x.val y.val :=
  keep_path (fun _ _ e => h (.edge (.inl e))) (fun _ _ =>
    ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩) x y

theorem narrow_face (h : segregated s P) (x y) :
    Orbit (narrow s P h).face x y ↔ Orbit s.face x.val y.val :=
  keep_path (fun _ _ e => h (s.walk_rim (.edge e))) (fun _ _ =>
    ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩) x y

theorem narrow_group (h : segregated s P) (x y) :
    (narrow s P h).group x y ↔ s.group x.val y.val :=
  keep_path (fun _ _ e => h (.edge e))
    (fun _ _ => or_congr ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
      ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩) x y

variable [Listed X]

theorem narrow_counts (h : segregated s P) :
    (narrow s P h).mass = size (fun x : Subtype P => s.t x.val ≠ x.val) ∧
    (narrow s P h).components = parts (fun x : Subtype P => s.group x.val) ∧
    cycles (narrow s P h).r = parts (fun x : Subtype P => Orbit s.r x.val) ∧
    cycles (narrow s P h).face = parts (fun x : Subtype P => Orbit s.face x.val) := by
  refine ⟨size_ext (fun _ => not_congr
    ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩),?_,?_,?_⟩
  · apply parts_eq
    intro x y
    rw [Rig.same,Rig.same,narrow_group]
  · apply parts_eq
    intro x y
    rw [orb_eq (narrow s P h).perm,orb_eq s.perm,narrow_r]
  apply parts_eq
  intro x y
  rw [orb_eq (narrow s P h).face_inj,orb_eq s.face_inj,narrow_face]

theorem narrow_planar (m : s.planar) (h : segregated s P) :
    (narrow s P h).planar := by
  obtain ⟨u,v,w,z⟩ := narrow_counts h
  obtain ⟨a,b,c,d⟩ := narrow_counts h.other
  have k := (narrow s (compl P) h.other).euler_le
  have ms : s.mass = (narrow s P h).mass + (narrow s (compl P) h.other).mass := by
    rw [u,a]; exact size_partition _ P
  have cs : s.components = (narrow s P h).components + (narrow s (compl P) h.other).components := by
    rw [v,b]
    exact parts_partition _ P (fun _ _ eq => h (s.same.mp eq))
  have vs : cycles s.r = cycles (narrow s P h).r + cycles (narrow s (compl P) h.other).r := by
    rw [w,c]
    exact parts_partition _ P (fun _ _ eq => h (s.walk_star ((orb_eq s.perm).mp eq)))
  have fs : cycles s.face = cycles (narrow s P h).face +
      cycles (narrow s (compl P) h.other).face := by
    rw [z,d]
    exact parts_partition _ P (fun _ _ eq => h (s.walk_rim ((orb_eq s.face_inj).mp eq)))
  unfold Rig.planar Rig.score at m ⊢
  unfold Rig.score at k
  rw [ms,cs,vs,fs] at m
  omega

end Reach.Wagner
