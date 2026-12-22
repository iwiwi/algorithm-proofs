module
public import Reach.Serve

@[expose] public section

/-! Manufacture a panel, including its orders, voltage and orientation
information, directly from the rotation of the ambient finite map.
No ordered lists or certificate relations are input at a cluster. -/
namespace Reach.Tape
open Flux Words Boundary Ribbons
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    {p : Ends V E} {d : Ends F E} {L : List E} {r : Dart E → Dart E}
    {j : V → Nat} {a : Signal V} {t : PredV E} {B W : Nat}

structure Drawing (p : Ends V E) (d : Ends F E) (r : Dart E → Dart E) (L : List E)
    (j : V → Nat) (B : Nat) (t : PredV E) : Prop where
  surface : ∃ vs fs, Sphere p d L vs fs
  spin : Orders p d r
  all : ∀ e, e ∈ L
  labels : Inject j
  limit : ∀ x, j x < B
  covers : ∀ e, Path (links p t) (p e).1 (p e).2

def uniqueSlots (p : Ends V E) (a : Signal V) :=
  ∀ x y, unglued p a (internal p a) x → unglued p a (internal p a) y →
    site p x = site p y → x = y

def sparse (p : Ends V E) (t : PredV E) (a : Signal V) :=
  Budget (fun e => t e ∧ cut p a e) 2

def pinsOf (p : Ends V E) (a : Signal V) :=
  {x // unglued p a (internal p a) x}

omit [DecidableEq V] [DecidableEq E] [DecidableEq F] in
theorem pinsOf_gates : Gates p a (internal p a) (fun x : pinsOf p a => x.val) :=
  ⟨fun h => Subtype.ext h, fun x =>
    ⟨fun ⟨z,eq⟩ => eq ▸ z.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩⟩

structure Encodes (a : Signal V) (j : V → Nat) (R : Panel (relabel p j) d r L) : Prop where
  tag : ∀ x, R.area (j x) = a x
  back : ∀ y, R.openSet y → ∃ x, j x = y

namespace Encodes
variable {R : Panel (relabel p j) d r L}

omit [DecidableEq E] [DecidableEq V] in
theorem keep (h : Encodes (p := p) a j R) : R.keep = internal p a := by
  funext e
  simp [Panel.keep,internal,relabel,h.tag]

omit [DecidableEq E] [DecidableEq V] in
theorem bounded (h : Encodes (p := p) a j R) (lim : ∀ x, j x < B) : R.small B := by
  intro x v
  obtain ⟨w,rfl⟩ := h.back x v
  exact lim w

omit [DecidableEq E] [DecidableEq V] in
theorem perimeter (h : Encodes (p := p) a j R) (n : Budget (cut p a) W) :
    R.perimeter W := by
  apply n.sub (Nat.le_refl _)
  intro e v
  simpa [cut,relabel,h.tag] using v

end Encodes

omit [DecidableEq E] [DecidableEq V] [DecidableEq F] in
theorem internal_tag {b : Signal Nat} (tag : ∀ x, b (j x) = a x) :
    internal (relabel p j) b = internal p a := by
  funext e; simp [internal,relabel,tag]

omit [DecidableEq V] in
theorem constant_face {X : Type} {i : F → F} {u : X → Dart E} {b : Signal Nat}
    {P : Ends Nat E} {k : Signal E} (h : Region P d r i b k L)
    (flat : exactGradients P (L.filter k)) (full : Full d L) (root : F) :
    Budget (imageOf (anchor (relabel d i) u)) 2 := by
  refine ⟨[i root],by simp,?_⟩
  rintro _ ⟨x,rfl⟩
  rw [anchor,relabeled,List.mem_singleton]
  exact all_same h flat full _ _

theorem fabric (g : Drawing p d r L j B t) (non : ∃ x, a x = true)
    (paths : induced p L a) (uniq : uniqueSlots p a)
    (faces : sparse p t a ∨ exactGradients (relabel p j) (L.filter (internal p a))) :
    ∃ R : Panel (relabel p j) d r L, Encodes (p := p) a j R := by
  obtain ⟨vs,fs,map⟩ := g.surface
  let u := fun x : pinsOf p a => x.val
  have gates : Gates p a (internal p a) u := pinsOf_gates
  have diff : Inject (anchor p u) :=
    fun {x y} h => Subtype.ext (uniq _ _ x.property y.property h)
  obtain ⟨b,s,v⟩ := labels_exist g.labels a
  obtain ⟨i,cl⟩ := collapse d L (internal p a)
  obtain ⟨root,_⟩ := map.faces.root
  have O := (make_region map g.spin g.all cl non paths).rename g.labels s v ⟨root⟩
  have bound : Budget (imageOf (anchor (relabel d i) u)) 2 := by
    rcases faces with few|flat
    · exact at_most map g.all cl gates (fun _ _ => g.all _) (fun _ _ => g.covers _) few
    · exact constant_face O flat map.dualConnected root
  obtain ⟨z,_⟩ := survey O (gates.rename s) map.faces (anchor_inj g.labels diff) bound
  have y : Survey (relabel p j) d r L b (internal (relabel p j) b) u := by
    rw [internal_tag s]; exact z
  exact ⟨⟨b,pinsOf p a,u,y⟩,s,v⟩

end Reach.Tape
