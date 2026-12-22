module
public import Reach.KeyReverse

@[expose] public section

/-! Preserving the component enumeration. A local change of flags or order replaces at most the component containing the specified vertex. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
open Thirds Pairs Ports
variable {a : Layout X} {b : Layout Y}

def listedPart (G : Graph n) (x : {v // endAt G v}) := onSet G (Path G x.val)

theorem enum_map_eq (p : G = H)
    (f : Labels (listedPart G) → Block n) (u : Labels (listedPart H) → Block n)
    (same : ∀ i j, i.val = j.val → f i = u j) :
    (enum _).map f = (enum _).map u := by
  subst H
  exact congrArg (List.map · (enum _)) (funext fun i => same i i rfl)

structure Steady (a : Layout X) (b : Layout Y) : Prop where
  same : ground X = ground Y
  slot : ∀ e, live X e → a.a e = b.a e

structure Local (a : Layout X) (b : Layout Y) (x : Fin n) : Prop extends Steady a b where
  off : ∀ e, live X e → ¬ Path (ground X) x e.1 →
    (active X e ↔ active Y e) ∧ a.r e = b.r e

namespace Steady
variable (t : Steady a b)
include t

theorem rev : Steady b a := by
  refine ⟨t.same.symm,?_⟩
  intro e m
  unfold live at m
  rw [←t.same] at m
  exact (t.slot e m).symm

theorem part_at (x : Fin n) : part X x = part Y x := by rw [part,part,t.same]

theorem used_at (x : Fin n) : used X x ↔ used Y x := by rw [used,used,t.same]

theorem unchanged (flags : ∀ e, live X e → (active X e ↔ active Y e))
    (rot : ∀ e, live X e → a.r e = b.r e) :
    PlaneSteps a.atlas b.atlas 0 := by
  apply PlaneSteps.keep
  change (a.maps.map Pairs.Map.asGroup) = (b.maps.map Pairs.Map.asGroup)
  rw [Layout.maps,Layout.maps,List.map_map,List.map_map]
  refine enum_map_eq t.same a.block b.block ?_
  intro i j eq
  exact a.stable b eq (fun _ m => flags _ (island_live _ _ m))
    (fun _ m => rot _ (island_live _ _ m)) (fun _ m => t.slot _ (island_live _ _ m))

end Steady

namespace Local
variable (q : Local a b x)
include q

theorem rev : Local b a x := by
  refine ⟨q.toSteady.rev,?_⟩
  intro e m n
  unfold live at m
  rw [←q.same] at m n
  have h := q.off _ m n
  exact ⟨h.1.symm,h.2.symm⟩

theorem unique {g : Block n} (u : used X x) (m : g ∈ a.atlas.groups)
    (n : g ∉ b.atlas.groups) : g = a.owner x u := by
  obtain ⟨y,v,rfl⟩ := a.owners m
  by_cases p : Path (ground X) y x
  · exact a.owner_eq p
  have w := (q.toSteady.used_at y).mp v
  have l (e) (h : active (part X y) e) :=
    q.off e h.2.2 fun t => p (h.1.trans ((ground_both X).rev t))
  have eq : a.owner y v = b.owner y w := a.keep_owner b (q.toSteady.part_at y)
    (fun _ h => (l _ h).1) (fun _ h => (l _ h).2) (fun _ h => q.slot _ h.2.2)
  exact (n (eq.symm ▸ b.owner_in w)).elim

theorem replaces (u : used X x) (v : used Y x) :
    Replace a.atlas.groups b.atlas.groups (a.owner x u) (b.owner x v) :=
  ⟨a.owner_in u,b.owner_in v,fun _ => q.unique u,fun _ => q.rev.unique v⟩

theorem toggle {y} (e : ground X x y)
    (bits : ∀ f, live X f → f ≠ (x,y) → f ≠ (y,x) → (active X f ↔ active Y f))
    (order : ∀ f, live X f → a.r f = b.r f) : PlaneSteps a.atlas b.atlas 3 := by
  have u : used X x := ⟨_,e⟩
  have v := (q.toSteady.used_at x).mp u
  have h := b.owner_fitted v
  rw [←q.toSteady.part_at] at h
  exact port_toggle (a.owner_fitted u) h (q.replaces u v) (e:=(x,y))
    (part_step e) (fun _ m => bits _ m.2.2) (fun _ m => q.slot _ m.2.2)
    (fun _ m => order _ m.2.2)

end Local

theorem reflects {b : Layout X} (q : Local a b x) (u : used X x)
    {t L} (cuts : Cuts (part X x) a.r b.r t L) :
    PlaneSteps a.atlas b.atlas (2*L.length+1) :=
  port_flip (a.owner_fitted u) (b.owner_fitted u) (q.replaces u u)
    (fun _ m => q.slot _ m.2.2) cuts

end Reach.Rotation
