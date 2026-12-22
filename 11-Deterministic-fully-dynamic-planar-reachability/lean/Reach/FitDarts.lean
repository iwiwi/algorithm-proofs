module
public import Reach.DartWorld

@[expose] public section

/-! Transport the chosen rotation and stable keys through the sphere and port constructors. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
open Pairs Ports
abbrev Block (n : Nat) := Group n (Place n) (Label n)
def key (g : Block n) (z : g.c.ports) : Key n :=
  (g.vertex (site g.c.f.p z),g.vertex (site g.c.f.p (twin z)))

structure Fitted (G X : Graph n) (r : Key n → Key n) (a : Key n → Nat)
    (g : Block n) : Prop where
  labels : Inject g.vertex
  vertices : ∀ v, ran g.vertex v ↔ endAt G v
  darts : ∀ e, ran (key g) e ↔ active G e
  name : ∀ z, g.c.a z = a (key g z)
  flag : ∀ z, g.c.M z = true ↔ active X (key g z)
  turn : ∀ z, key g (g.c.f.r z) = r (key g z)

variable {r s : Key n → Key n} {a b : Key n → Nat} {g h : Block n}

theorem key_twin (g : Block n) (z : g.c.ports) : key g (twin z) = (key g z).swap := by
  simp only [key,twin_twin,Prod.swap]

theorem Fitted.edge (c : Fitted G X r a g) (z) : active G (key g z) :=
  (c.darts _).mp ⟨z,rfl⟩

theorem Fitted.used (c : Fitted G X r a g) (v) : endAt G (g.vertex v) :=
  (c.vertices _).mp ⟨v,rfl⟩

theorem Fitted.unique (c : Fitted G X r a g) : Inject (key g) := by
  intro x y e
  exact g.c.inject ((c.name x).trans ((congrArg _ e).trans (c.name y).symm))

theorem Fitted.adjust (f : Fitted G X r a g)
    (bit : ∀ e, active G e → (active X e ↔ active Y e))
    (rot : ∀ e, active G e → r e = s e)
    (slot : ∀ e, active G e → a e = b e) : Fitted G Y s b g :=
  ⟨f.labels,f.vertices,f.darts,fun z => (f.name z).trans (slot _ (f.edge _)),
    fun z => (f.flag z).trans (bit _ (f.edge _)),fun z => (f.turn z).trans (rot _ (f.edge _))⟩

theorem read_orders (d : Drawing G) :
    ∃ r, Orders (d.ends d.p) (d.ends d.region) r ∧
      ∀ z, d.read (r z) = d.s.r (d.read z) := by
  obtain ⟨inv,e⟩ := Classical.axiomOfChoice d.read_onto
  let r := fun x => inv (d.s.r (d.read x))
  have comm (x) : d.read (r x) = d.s.r (d.read x) := e _
  refine ⟨r,⟨?_,?_,?_,?_⟩,comm⟩
  · intro x y h
    exact d.read_inj (d.s.perm (((comm x).symm.trans (congrArg d.read h)).trans (comm y)))
  · intro x
    rw [d.endpoint,d.endpoint,comm]; exact label_inj (d.spot.next _)
  · intro x
    rw [d.endpoint,d.endpoint,comm,d.read_twin]; exact label_inj (d.region_next _)
  intro x y h
  rw [d.endpoint,d.endpoint] at h
  have t := (d.spot _ _).mpr (congrArg Labels.val h)
  have c (z) : inv (d.read z) = z := d.read_inj (e _)
  have m : Orbit r (inv (d.read x)) (inv (d.read y)) :=
    orbit_map (k:=inv) (fun z => by change inv _ = inv (d.s.r (d.read (inv z))); rw [e]) t
  rwa [c,c] at m

theorem fitted_map (d : Drawing G) (k : agrees d r)
    (sub : ∀ e, active G e → live X e) (slots : addresses X a) :
    ∃ g : Pairs.Map n, Fitted G X r a g.asGroup := by
  classical
  obtain ⟨o,t,m⟩ := read_orders d
  obtain ⟨x⟩ := d.dart
  letI : Nonempty (Labels d.p) := ⟨label _ x⟩
  letI : Nonempty (Labels d.region) := ⟨label _ x⟩
  let f : Ports.Frame (Labels d.p) (Labels d.region) d.Ed :=
    ⟨_,_,o,t,fun z => Classical.choose (Ports.before t z),
      fun z => Classical.choose_spec (Ports.before t z),
      (allDarts (enum d.Ed)).idxOf,fun {_ _} e =>
        Contours.idx_unique (all_slots all _) (all_slots all _) e⟩
  let tag := fun z => ray d (d.read z)
  have m' (z) : live X (tag z) := sub _ (d.edge _)
  have ia : Inject (a ∘ tag) :=
    fun {v w} h => d.read_inj (ray_inj d (slots.2 _ (m' v) _ (m' w) h))
  have sizeV : (enum (Labels d.p)).length ≤ n := by
    have l := fin_capacity (map_nd (j:=Labels.val (p:=d.p)) (unique _) (fun _ _ _ _ e => label_inj e))
    simpa using l
  let c : Component n :=
    { V:=Labels d.p, F:=Labels d.region, E:=d.Ed, f:=f, U:=enum _, W:=enum _, L:=enum _,
      M:=fun z => decide (active X (tag z)), a:=a ∘ tag,
      sphere:=t.sphere (listing_all _) (listing_all _) (unique _) all d.connected_primal
        d.connected_dual d.euler, simple:=d.proper, labels:=all, root:=d.ed_live, inject:=ia,
      limit:=fun z => slots.1 _ (m' z), size:=sizeV }
  let g : Pairs.Map n := ⟨c,Labels.val⟩
  have e (z : Dart d.Ed) : key g.asGroup z = tag z := by
    change ((site (d.ends d.p) z).val,(site (d.ends d.p) (twin z)).val) = _
    rw [d.endpoint,d.endpoint,d.read_twin]; rfl
  refine ⟨g,label_inj,?_,?_,?_,?_,?_⟩
  · intro v
    rw [d.at_iff]
    exact ⟨fun ⟨l,h⟩ => h ▸ l.seen,fun ⟨z,h⟩ => ⟨label _ z,h⟩⟩
  · intro u
    rw [← ray_image d u]
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨_,(e z).symm⟩
    rintro ⟨z,rfl⟩
    obtain ⟨w,rfl⟩ := d.read_onto z
    exact ⟨_,e w⟩
  · intro z; exact congrArg a (e z).symm
  · intro z; exact (decide_eq_true_iff (p := active X (tag z))).trans (iff_of_eq (congrArg (active X) (e z).symm))
  intro z
  change key g.asGroup (o z) = r (key g.asGroup z)
  refine (e (o z)).trans (Eq.trans ?_ (congrArg r (e z).symm))
  unfold tag
  exact (congrArg (ray d) (m z)).trans (k _)

end Reach.Rotation
