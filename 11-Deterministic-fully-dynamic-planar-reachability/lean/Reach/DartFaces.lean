module
public import Reach.DartDrawing

@[expose] public section

/-! The vertices and faces are images of dart label functions. For a
loopless drawing on ordered labels, keep one dart per pair as an edge. -/
namespace Reach.Wagner
open Flux Tape
variable {X V Y : Type} {n : Nat} {G : Rel (Fin n)}

structure Labels (p : X → V) where
  val : V
  seen : ran p val

def label (p : X → V) (x : X) : Labels p := ⟨p x, x,rfl⟩
theorem label_inj {p : X → V} : Inject (Labels.val (p:=p)) := by
  rintro ⟨u,_⟩ ⟨v,_⟩ e
  cases e; rfl

theorem on_labels (p : X → V) (v : Labels p) : ran (label p) v := by
  obtain ⟨x,h⟩ := v.seen
  exact ⟨x,label_inj h⟩

instance listedLabels [Listed X] (p : X → V) : Listed (Labels p) :=
  of_cover ((enum X).map (label p)) (fun v => by
    obtain ⟨x,e⟩ := on_labels p v
    exact List.mem_map.mpr ⟨x,all _,e⟩)

theorem label_pop [Listed X] (p : X → V) : pop (Labels p) = parts p := by
  have z : ran (Labels.val (p:=p)) = ran p := by
    funext v; apply propext
    exact ⟨fun ⟨w,e⟩ => e ▸ w.seen,fun ⟨x,e⟩ => ⟨label p x,e⟩⟩
  rw [←size_ran (f:=Labels.val (p:=p)) label_inj,z,parts]

theorem pop_pair (X : Type) [Listed X] : pop (Dart X) = 2*pop X := by
  rw [pop_of_list _ (Thirds.darts_unique (unique X)) (all_slots all),all_length]
  rfl

theorem pop_congr [Listed X] [Listed Y] (f : X → Y) (i : Inject f) (u : ∀ y, ran f y) :
    pop X = pop Y := by
  rw [←size_ran (f:=f) i,size_ext (B:=fun _ => True) (fun y => iff_true_intro (u y)),size_all]

namespace Drawing
variable (d : Drawing G)
abbrev Ed := {x : d.X // (d.p x).val < (d.p (d.s.t x)).val}
def read (x : Dart d.Ed) : d.X := if x.2 then d.s.t x.1.val else x.1.val

theorem read_twin (x : Dart d.Ed) : d.read (twin x) = d.s.t (d.read x) := by
  obtain ⟨e,b⟩ := x; cases b <;> simp [twin,read,d.s.inv]

theorem read_inj : Inject d.read := by
  rintro ⟨a,x⟩ ⟨b,y⟩ eq
  have e (u v : d.Ed) (t : d.s.t u.val = v.val) : False := by
    have h := v.property
    rw [← t,d.s.inv] at h
    exact Nat.lt_asymm u.property h
  cases x <;> cases y <;> simp [read] at eq ⊢
  · exact Subtype.ext eq
  · exact (e b a eq.symm).elim
  · exact (e a b eq).elim
  exact Subtype.ext (d.s.mate eq)

theorem read_onto (x : d.X) : ran d.read x := by
  have ne : (d.p x).val ≠ (d.p (d.s.t x)).val := fun e => d.different _ (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne ne with l | l
  · exact ⟨(⟨x,l⟩,false),rfl⟩
  have k : (d.p (d.s.t x)).val < (d.p (d.s.t (d.s.t x))).val := by rw [d.s.inv]; exact l
  exact ⟨(⟨d.s.t x,k⟩,true),d.s.inv x⟩

theorem ed_live : Nonempty d.Ed := by
  obtain ⟨x⟩ := d.dart
  obtain ⟨z,_⟩ := d.read_onto x
  exact ⟨z.1⟩

def ends (p : d.X → Y) : Ends (Labels p) d.Ed :=
  fun e => (label p (d.read (e,false)),label p (d.read (e,true)))

theorem endpoint (p : d.X → Y) (x : Dart d.Ed) :
    site (d.ends p) x = label p (d.read x) := by
  obtain ⟨_,b⟩ := x; cases b <;> rfl

theorem at_vertex (p : d.X → Y) (x : d.X) :
    whole (d.ends p) (enum d.Ed) (label p x) (label p (d.s.t x)) := by
  obtain ⟨u,rfl⟩ := d.read_onto x
  rw [←d.read_twin,←d.endpoint,←d.endpoint]
  exact ⟨_,all _,Tape.ends _ _⟩

theorem reach_labels (p : d.X → Y)
    (h : ∀ x, Path (whole (d.ends p) (enum d.Ed)) (label p x) (label p (d.s.r x))) :
    Full (d.ends p) (enum d.Ed) := by
  intro u v
  obtain ⟨x,rfl⟩ := on_labels p u
  obtain ⟨y,rfl⟩ := on_labels p v
  have r := d.connected x y
  induction r with
  | nil => exact .nil
  | @step a b _ e ih =>
    rcases e with rfl | rfl
    · exact ih.trans (h a)
    exact ih.step (d.at_vertex p a)

abbrev region := Orbit d.s.face

theorem region_next (x : d.X) : d.region (d.s.r x) = d.region (d.s.t x) := by
  symm
  apply (orb_eq d.s.face_inj).mpr
  exact .edge (by rw [Step,Rig.face,Function.comp_apply,d.s.inv])

theorem connected_primal : Full (d.ends d.p) (enum d.Ed) := by
  apply d.reach_labels
  intro x
  have eq : label d.p (d.s.r x) = label d.p x := label_inj (d.spot.next _)
  rw [eq]; exact .nil

theorem connected_dual : Full (d.ends d.region) (enum d.Ed) := by
  apply d.reach_labels
  intro x
  have eq : label d.region (d.s.r x) = label d.region (d.s.t x) := label_inj (d.region_next _)
  rw [eq]; exact .edge (d.at_vertex _ _)

theorem euler :
    (enum (Labels d.p)).length + (enum (Labels d.region)).length =
    (enum d.Ed).length + 2 := by
  have bij : 2*pop d.Ed = pop d.X := by
    rw [←pop_pair]; exact pop_congr d.read d.read_inj d.read_onto
  have stars : parts d.p = cycles d.s.r :=
    parts_eq (fun x y => by rw [orb_eq d.s.perm,d.spot])
  change pop (Labels d.p) + pop (Labels d.region) = pop d.Ed + 2
  rw [label_pop,label_pop,stars]
  change cycles d.s.r + cycles d.s.face = _
  have h := d.exact_euler
  omega

theorem rotations : ∃ r, Orders (d.ends d.p) (d.ends d.region) r := by
  obtain ⟨inv,e⟩ := Classical.axiomOfChoice d.read_onto
  let r := fun x => inv (d.s.r (d.read x))
  have comm (x) : d.read (r x) = d.s.r (d.read x) := e _
  refine ⟨r,?_,?_,?_,?_⟩
  · intro a b h
    exact d.read_inj (d.s.perm (((comm a).symm.trans (congrArg _ h)).trans (comm b)))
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

theorem proper : Ports.Simple (d.ends d.p) := by
  constructor
  · intro x e
    rw [d.endpoint,d.endpoint,d.read_twin] at e
    exact d.different _ (congrArg Labels.val e)
  intro x y h k
  rw [d.endpoint,d.endpoint,d.read_twin,d.read_twin] at k
  rw [d.endpoint,d.endpoint] at h
  exact d.read_inj (d.simple _ _ (congrArg Labels.val h) (congrArg Labels.val k))

theorem raw (d : Drawing G) : ∃ a : Pairs.Raw n, (∀ x, x ∈ a.names ↔ endAt G x) ∧
    ∀ u v, a.arc u v ↔ G u v := by
  classical
  obtain ⟨r,o⟩ := d.rotations
  obtain ⟨x⟩ := d.dart
  letI : Nonempty (Labels d.p) := ⟨label _ x⟩
  letI : Nonempty (Labels d.region) := ⟨label _ x⟩
  let a : Pairs.Raw n :=
    { V:= Labels d.p, F:= Labels d.region, E:=d.Ed, p:=d.ends d.p, d:=d.ends d.region,
      r:=r, order:=o, U:=enum _, W:=enum _, L:=enum _,
      sphere:=o.sphere (listing_all _) (listing_all _) (unique _) all d.connected_primal
        d.connected_dual d.euler,
      simple:=d.proper, all:=all, edge:=d.ed_live, label:=Labels.val, inject:=label_inj }
  refine ⟨a,?_,?_⟩
  · intro y
    change y ∈ (enum (Labels d.p)).map Labels.val ↔ _
    rw [d.at_iff,List.mem_map]
    exact ⟨fun ⟨u,_,e⟩ => e ▸ u.seen,fun ⟨v,e⟩ => ⟨label _ v,all _,e⟩⟩
  intro u v
  change (∃ z, (site (d.ends d.p) z).val = u ∧ (site (d.ends d.p) (twin z)).val = v) ↔ _
  simp only [d.endpoint,d.read_twin]
  rw [d.joins]
  constructor
  · rintro ⟨y,rfl,rfl⟩
    exact ⟨d.read y,d.active _,rfl,rfl⟩
  rintro ⟨y,_,rfl,rfl⟩
  obtain ⟨z,rfl⟩ := d.read_onto y
  exact ⟨z,rfl,rfl⟩

end Drawing
end Reach.Wagner
