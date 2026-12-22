module
public import Reach.Peripheral

@[expose] public section

/-! Identify darts by their ordered labels, independently of the rotation. -/
namespace Reach.Rigidity
open Wagner Flux Tape Model
variable {n : Nat} {G : Graph n}

variable (d w : Drawing G)

theorem dart_match (x : d.X) : ran (Rotation.ray w) (Rotation.ray d x) :=
  (Rotation.ray_image w _).mpr ((Rotation.ray_image d _).mp ⟨_,rfl⟩)

noncomputable def send (x : d.X) : w.X := Classical.choose (dart_match d w x)

theorem ray_send (x : d.X) : Rotation.ray w (send d w x) = Rotation.ray d x :=
  Classical.choose_spec (dart_match d w x)

theorem send_tail (x : d.X) : w.p (send d w x) = d.p x :=
  congrArg Prod.fst (ray_send d w x)

theorem send_mate (x : d.X) : send d w (d.s.t x) = w.s.t (send d w x) := by
  apply Rotation.ray_inj w
  rw [ray_send, Rotation.ray_twin, Rotation.ray_twin, ray_send]

theorem send_rev (x : d.X) : send w d (send d w x) = x := by
  apply Rotation.ray_inj d
  rw [ray_send,ray_send]

theorem send_inj : Inject (send d w) := by
  intro x y h
  rw [←send_rev d w x,h,send_rev]

theorem send_onto (z : w.X) : ran (send d w) z := ⟨_,send_rev w d z⟩

theorem exchange_dual : ∃ r, Orders (w.ends (d.region ∘ send w d)) (w.ends w.p) r := by
  let m := send w d ∘ w.read
  have inj : Inject m := fun h => w.read_inj (send_inj w d h)
  have onto (z) : ran m z := by
    obtain ⟨x,rfl⟩ := send_onto w d z
    obtain ⟨y,rfl⟩ := w.read_onto x
    exact ⟨y,rfl⟩
  obtain ⟨inv,e⟩ := Classical.axiomOfChoice onto
  let r := fun x => inv (d.s.face (m x))
  have comm (x) : m (r x) = d.s.face (m x) := e _
  refine ⟨r,?_,?_,?_,?_⟩
  · intro a b h
    exact inj (d.s.face_inj (((comm a).symm.trans (congrArg _ h)).trans (comm b)))
  · intro z
    rw [w.endpoint,w.endpoint]
    apply label_inj
    change d.region (m (r z)) = d.region (m z)
    rw [comm]
    exact ((orb_eq d.s.face_inj).mpr (same.next d (m z))).symm
  · intro z
    rw [w.endpoint,w.endpoint,w.read_twin]
    apply label_inj
    change w.p (w.read (r z)) = w.p (w.s.t (w.read z))
    rw [← send_tail w d, ← send_tail w d (w.s.t _), send_mate]
    change d.p (m (r z)) = d.p (d.s.t (m z))
    rw [comm,d.face_label]
  intro x y h
  rw [w.endpoint,w.endpoint] at h
  have t : same d (m x) (m y) := (orb_eq d.s.face_inj).mp (congrArg Labels.val h)
  have c (z) : inv (m z) = z := inj (e _)
  have u : Orbit r (inv (m x)) (inv (m y)) :=
    orbit_map (k:=inv) (fun z => by change inv _ = inv (d.s.face (m (inv z))); rw [e]) t
  rwa [c,c] at u

end Reach.Rigidity
