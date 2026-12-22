module
public import Reach.WheelRows

@[expose] public section

/-! Rotation correctness and a size bound for the complete port expansion. -/
namespace Reach.Wheel
open Flux Tape Alg Ports
variable {V E F : Type} {f : Frame V F E}
  {L : List E} {U : List V} {W : List F} {x y : Dart E} {i k n R : Nat}

variable {D : Needles}
namespace Written
variable (w : Written f D)
include w

theorem radial_mem (x : Dart E) : actual f (f.rad x) ∈ draw D := by
  exact List.mem_flatMap.mpr ⟨_,(w _).mpr ⟨x,rfl⟩,by
    simp only [emit,needle,w.read,radial_form,List.mem_cons,true_or]⟩

theorem rim_mem (z : f.Rim) :
    actual f (f.front z) ∈ draw D ∧ actual f (f.back z) ∈ draw D := by
  have m (a) (p : a ∈ emit (index D) (needle f z.val)) : a ∈ draw D :=
    List.mem_flatMap.mpr ⟨_,(w _).mpr ⟨z.val,rfl⟩,p⟩
  exact ⟨m _ (by rw [w.both z]; simp),m _ (by rw [w.both z]; simp)⟩

theorem table : Foil.Table f.ends f.rot (label f) f.rank (name f) (draw D) := by
  refine ⟨label_inj f,f.distinct,name_inj f,fun a => ?_⟩
  constructor
  · intro t
    obtain ⟨b,m,p⟩ := List.mem_flatMap.mp t
    obtain ⟨x,rfl⟩ := (w _).mp m
    by_cases g : f.keep x
    · rw [w.both ⟨x,g⟩] at p
      simp only [List.mem_cons,List.not_mem_nil,or_false] at p
      rcases p with p|p|p <;> exact ⟨_,p.symm⟩
    rw [w.skip g,List.mem_singleton] at p
    exact ⟨_,p.symm⟩
  rintro ⟨x,rfl⟩
  rcases f.darts x with ⟨a,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩
  · exact w.radial_mem _
  · exact (w.rim_mem _).1
  exact (w.rim_mem _).2

theorem tree [DecidableEq V] [DecidableEq F] [DecidableEq E] (s : Sphere f.p f.d L U W)
    (all : ∀ e, e ∈ L) (root : Nonempty E) (pos : 0 < R) :
    Foil.Planted f.ends (f.labels L) (label f) (Foil.tags (draw D) R) R (draw D).length := by
  classical
  letI : Nonempty f.Edge := ⟨.inl (Classical.choice root)⟩
  exact Foil.planted w.table (f.sphere s all root) f.orders (f.labels_all all) (f.cubic s.labels) pos
end Written

theorem emit_bound (T : Tree Nat) (a : Needle) : (emit T a).length ≤ 3 := by
  simp only [emit]
  split <;> simp

theorem draw_bound (D : Needles) : (draw D).length ≤ 3*D.length := by
  unfold draw
  generalize index D = t
  induction D with
  | nil => simp
  | cons a D ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have := emit_bound t a
    omega

end Reach.Wheel
