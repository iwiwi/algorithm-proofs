module
public import Reach.PortOrder

@[expose] public section

/-! Paths through the expanded rotation, including antiparallel arcs. -/
namespace Reach.Ports.Frame
open Flux Tape
variable {V E F : Type} (f : Frame V F E) {L : List E} {U : List V} {W : List F}
    {x y : Dart E}

open Thirds
variable (b : Signal (Dart E))

theorem step (x : Dart E) : Path (graphOf f.ends (f.dir b)) x (f.r x) := by
  by_cases u : f.keep x
  · exact .edge ⟨f.front ⟨x,u⟩,rfl,rfl,rfl⟩
  by_cases h : f.r x = x
  · rw [h]; exact .nil
  exact .edge ⟨f.back ⟨_,f.alternative u h⟩,rfl,f.skipped u,rfl⟩

theorem along (e : site f.p x = site f.p y) : Path (graphOf f.ends (f.dir b)) x y := by
  apply (f.order.runs _ _ e).expand
  intro x y g
  change f.r x = y at g
  subst y; exact f.step b _

theorem radial (x : Dart E) (on : b x = true) :
    graphOf f.ends (f.dir b) x (twin x) :=
  ⟨f.rad x,on,f.site_rad x,f.site_rad (twin x)⟩

theorem project {x y : Dart E} (e : graphOf f.ends (f.dir b) x y) :
    Path (graphOf f.p b) (site f.p x) (site f.p y) := by
  obtain ⟨a,l,rfl,rfl⟩ := e
  rcases f.darts a with ⟨x,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩
  · change Path _ _ (site _ (site _ (f.rad (twin x))))
    rw [f.site_rad,f.site_rad]
    exact .edge ⟨_,l,rfl,rfl⟩
  · change Path _ (site f.p z.val) (site f.p (f.r z.val))
    rw [f.order.tail]; exact .nil
  · change Path _ (site f.p (f.r z.val)) (site f.p z.val)
    rw [f.order.tail]; exact .nil

theorem expand {j : V → Dart E} (atSite : ∀ v, site f.p (j v) = v) :
    Expansion (graphOf f.p b) (graphOf f.ends (f.dir b)) j (site f.p) := by
  refine ⟨atSite,?_,fun _ _ h => f.project b h⟩
  rintro _ _ ⟨x,m,rfl,rfl⟩ _
  exact ((f.along b (atSite _)).step (f.radial b x m)).trans (f.along b (atSite _).symm)

theorem all_radials {A C : Type} {p : Ends A C} {L : List C}
    (all : ∀ e, e ∈ L) : graphOf p ones = whole p L := by
  funext x y
  apply propext
  constructor
  · rintro ⟨z,_,rfl,rfl⟩
    exact ⟨_,all _,Tape.ends _ _⟩
  rintro ⟨e,_,m⟩
  obtain ⟨z,_,h,g⟩ := as_slot m
  exact ⟨_,rfl,h,g⟩

theorem connected (a : Full f.p L) (all : ∀ e, e ∈ L) (root : Nonempty E) :
    Full f.ends (f.labels L) := by
  obtain ⟨j,h⟩ := f.representative a root
  have k := f.expand ones h
  have same : f.dir ones = ones := by
    funext z
    rcases z with ⟨x|v,b⟩ <;> rfl
  rw [same,all_radials all,all_radials (f.labels_all all)] at k
  intro x y
  have left := f.along ones (h (site f.p x)).symm
  have right := f.along ones (h (site f.p y))
  rw [same,all_radials (f.labels_all all)] at left right
  exact (left.trans (k.lift (a _ _))).trans right

end Reach.Ports.Frame
