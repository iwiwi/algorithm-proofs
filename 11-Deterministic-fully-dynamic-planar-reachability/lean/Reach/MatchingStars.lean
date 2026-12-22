module
public import Reach.ToSupport

@[expose] public section

/-! With injective labels on endpoint pairs, two clean incidences
necessarily carry the same controller edge, even if the local
orientation of the edge has changed. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports
variable {V E : Type} [DecidableEq V] {p : Ends V E} {U : List V}
  {N : V → Nat} {S : PredV E} {s z z' : Live E} {A B C : V → VertexTree V}
  {next : Live E → Operation E → Live E} {inv : Live E → Prop}
  {step : Live E → (V → VertexTree V) → Operation E → V → VertexTree V}
  {n i j k b : Nat} {D : PredV Nat} {bank old : Cache} {scope : Signal Nat}
  {c : Component n} {ι : c.ports → V} {η : c.f.Edge → E}
variable {g h : Group n V E} {G H : List (Group n V E)}
    {o a u : Cache} {pay time work : Nat}
open Naming

def stillPresent (G H : List (Group n V E)) (D : PredV Nat) :=
  ∀ g, g ∈ G → ∀ x, ¬D (g.c.a x) → ∃ h, h ∈ H ∧ ∃ y, g.c.a x = h.c.a y

structure OrderedEdit (G H : List (Group n V E)) (D : PredV Nat) : Prop where
  aligned : changesTo G H D
  stays : stillPresent G H D
  before : stillPresent H G D

omit [DecidableEq V] in
theorem edge_key {x : Dart g.c.f.Edge} {y : Dart h.c.f.Edge}
    (left : identifies p N g) (right : identifies p N h) (ij : Inject p) (u : Inject N)
    (eq : key g.c.f.ends g.c.a x = key h.c.f.ends h.c.a y) :
    g.key x.1 = h.key y.1 := by
  have r := (renumber g.c.f.ends g.c.a g.c.permute x).trans
    (eq.trans (renumber h.c.f.ends h.c.a h.c.permute y).symm)
  have w : Naming.pair g.c.support g.c.a x.1 = Naming.pair h.c.support h.c.a y.1 :=
    same_pair (x:=remap g.c.permute x) (y:=remap h.c.permute y)
      (normalize g.c.inject g.c.f.loopless) (normalize h.c.inject h.c.f.loopless) r
  apply ij
  rw [left.2.2.1,right.2.2.1]
  apply Prod.ext <;> apply u
  · exact (left.2.2.2 _).trans
      ((congrArg (4*·) (Prod.mk.inj w).1).trans (right.2.2.2 _).symm)
  exact (left.2.2.2 _).trans
    ((congrArg (4*·) (Prod.mk.inj w).2).trans (right.2.2.2 _).symm)

omit [DecidableEq V] in
theorem key_mem (t : g ∈ G) (i) : g.key i ∈ labelsOf G :=
  List.mem_flatMap.mpr ⟨_,t,List.mem_map.mpr ⟨_,g.c.all _,rfl⟩⟩

omit [DecidableEq V] in
theorem cross_old (l : Family p N G) (r : Family p N H) (z : OrderedEdit G H D)
    (ij : Inject p) (u : Inject N) (m : g ∈ G) (x : Dart g.c.f.Edge)
    (w : ¬D (g.c.a (site g.c.f.ends x))) : g.key x.1 ∈ labelsOf H := by
  obtain ⟨h,t,y,b⟩ := z.stays _ m _ w
  obtain ⟨_,e⟩ := z.aligned g m h t
  obtain ⟨d,_,a,_⟩ := (e.compare _ _ b w).around _ rfl
  have q := edge_key (l.labels _ m) (r.labels _ t) ij u a.pair
  rw [q]
  exact key_mem t d.1

omit [DecidableEq V] in
theorem cross_new (l : Family p N G) (r : Family p N H) (z : OrderedEdit G H D)
    (ij : Inject p) (u : Inject N) (m : h ∈ H) (x : Dart h.c.f.Edge)
    (w : ¬D (h.c.a (site h.c.f.ends x))) : h.key x.1 ∈ labelsOf G := by
  obtain ⟨g,t,y,b⟩ := z.before _ m _ w
  obtain ⟨_,e⟩ := z.aligned g t h m
  obtain ⟨d,_,a⟩ := (e.compare _ _ b.symm (by rw [← b]; exact w)).onto _ rfl
  have q := edge_key (l.labels _ t) (r.labels _ m) ij u a
  rw [← q]
  exact key_mem t d.1

end Reach.Pairs
