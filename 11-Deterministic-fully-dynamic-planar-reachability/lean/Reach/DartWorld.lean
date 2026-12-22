module
public import Reach.PortCapacity

@[expose] public section

/-! One global rotation specified by the ordered endpoints of each dart. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}

def part (X : Graph n) (x : Fin n) := onSet (ground X) (Path (ground X) x)
def used (X : Graph n) := endAt (ground X)

theorem part_live (t : used X x) : ∃ u, endAt (part X x) u :=
  ⟨x,(at_on_iff _).mpr ⟨t,.nil⟩⟩

theorem part_eq (w : Path (ground X) x y) : part X x = part X y := by
  have e : Path (ground X) x = Path (ground X) y := by
    funext z; apply propext
    exact ⟨fun p => ((ground_both X).rev w).trans p,fun p => w.trans p⟩
  rw [part,part,e]

theorem part_member (t : endAt (part X x) y) : part X x = part X y :=
  part_eq ((at_on_iff _).mp t).2

theorem part_step (u : ground X x y) : part X x x y := ⟨.nil,.edge u,u⟩

theorem part_drawing (p : planar X) (u : used X x) : Nonempty (Drawing (part X x)) :=
  connected_drawing _ _ ((ground_both X).on _) (fun _ t => t.2.2.1 rfl)
    ((ground_allowed p).sub (fun _ _ t => t.2.2))
    (region_linked (component_region (ground_both X) x)) (part_live u)

def ray (d : Drawing G) (z : d.X) : Key n := (d.p z,d.p (d.s.t z))
def agrees (d : Drawing G) (r : Key n → Key n) :=
  ∀ z, ray d (d.s.r z) = r (ray d z)

theorem ray_twin (d : Drawing G) (z : d.X) : ray d (d.s.t z) = (ray d z).swap := by
  simp only [ray,Prod.swap,d.s.inv]

theorem ray_inj (d : Drawing G) : Inject (ray d) :=
  fun {_ _} e => d.simple _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem ray_image (d : Drawing G) (e) : ran (ray d) e ↔ active G e := by
  constructor
  · rintro ⟨z,rfl⟩; exact d.edge _
  intro m
  obtain ⟨z,_,t,u⟩ := (d.joins _ _).mp m
  exact ⟨z,Prod.ext t u⟩

open Classical in
noncomputable def readNext (d : Drawing G) (e : Key n) :=
  if h : ran (ray d) e then ray d (d.s.r (Classical.choose h)) else e

theorem read_agrees (d : Drawing G) : agrees d (readNext d) := by
  intro z
  have m : ran (ray d) (ray d z) := ⟨_,rfl⟩
  rw [readNext,dite_eq_left m,ray_inj d (Classical.choose_spec m)]

def valid (X : Graph n) (r : Key n → Key n) :=
  ∀ x, used X x → ∃ d : Drawing (part X x), agrees d r

structure Layout (X : Graph n) where
  r : Key n → Key n
  a : Key n → Nat
  top : valid X r
  slots : addresses X a

open Classical in
noncomputable def pick (H : Graph n) (e : Key n) :=
  if h : Nonempty (Drawing H) then readNext (Classical.choice h) e else e

theorem initial_rotation (p : planar X) : ∃ r, valid X r := by
  refine ⟨fun e => pick (part X e.1) e,?_⟩
  intro x u
  have t := part_drawing p u
  let d := Classical.choice t
  refine ⟨d,?_⟩
  intro z
  have eq := part_member (X:=X) (x:=x) (d.present z)
  change ray d (d.s.r z) = pick (part X (d.p z)) (ray d z)
  rw [←eq,pick,dite_eq_left t]
  exact read_agrees d z

theorem layout_exists (p : planar X) : Nonempty (Layout X) := by
  obtain ⟨r,t⟩ := initial_rotation p
  obtain ⟨a,m⟩ := initial_addresses p
  exact ⟨r,a,t,m⟩

theorem valid.next {r : Key n → Key n} (v : valid X r) {e : Key n} (m : live X e) :
    live X (r e) ∧ (r e).1 = e.1 := by
  obtain ⟨d,t⟩ := v _ ⟨e.2,m⟩
  obtain ⟨z,k⟩ := (ray_image d e).mpr (part_step m)
  rw [←k,←t]
  exact ⟨(d.edge _).2.2,d.spot.next _⟩

end Reach.Rotation
