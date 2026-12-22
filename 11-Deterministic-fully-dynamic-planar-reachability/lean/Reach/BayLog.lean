module
public import Reach.BayAlign

@[expose] public section

/-! Completing the auxiliary face book around the two computed lists. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
variable {S : Sheet} [DecidableEq E] [DecidableEq F]
abbrev Log (p : Ends Nat E) (d : Ends F E) (r : Dart E → Dart E) (a : Signal Nat)
    (k : Signal E) (L : List E) := Survey p d r L a k (embed p a k)

variable {s : Log p d r a k L}

def placed (s : Log p d r a k L) (b : Bool) := (s.band b).flatMap s.arc

structure Match (s : Log p d r a k L) (S : Sheet) (j : Dart E → Nat) : Prop where
  equal : ∀ b, take (rings S) b = (placed s b).map j

theorem Atlas.aligned (h : Atlas p d r a k L i u j S) :
    ∃ s : Log p d r a k L, s.index = i ∧ Match s S j := by
  obtain ⟨g,A,o⟩ := compress _ (spin_inj h.land.rot k) _ (all_slots h.land.labels) _
    (gates p a k).inj
  obtain ⟨f,two,v,m,z⟩ := h.select
  have q (t : F) := h.deck o m z t
  have q2 (t : F) := Classical.choose_spec (q t)
  have e (t : F) := Classical.choose_spec (q2 t)
  let s : Log p d r a k L :=
    ⟨i,h.land,gates ..,h.unique,g,A,o,fun t => Classical.choose (q t),
      ⟨fun t => (e t).1,fun t => (e t).2.1⟩,fun t => Classical.choose (q2 t),
      fun t => (e t).2.2.1,fun t => (e t).2.2.2.1,f,two,v,m⟩
  refine ⟨s,rfl,⟨fun b => ?_⟩⟩
  change take (rings S) b = ((if b && !two then [] else Classical.choose (q2 (f b))).flatMap A).map j
  split
  · rename_i eq
    obtain ⟨rfl,n⟩ := Bool.and_eq_true_iff.mp eq
    exact z.one (by simpa using n)
  rename_i ne
  exact (e (f b)).2.2.2.2 b (by cases b; exact .inl rfl; exact .inr (by simpa using ne)) rfl

omit [DecidableEq E] in
theorem arc_live (s : Log p d r a k L) (b : Pin p a k) (m : x ∈ s.arc b) : live p a x := by
  have t := ((s.compress.leg b).walk.around m).1
  exact (s.region.stays (j:=tag d s.index b.val) ⟨b.property.1,rfl⟩ t).1

omit [DecidableEq E] in
theorem placed_live (s : Log p d r a k L) (u : x ∈ placed s b) : live p a x := by
  obtain ⟨y,_,v⟩ := List.mem_flatMap.mp u
  exact arc_live _ y v

omit [DecidableEq E] in
theorem placed_pins (s : Log p d r a k L) (b) :
    marks k (placed s b) = (s.band b).map (embed p a k) := by
  apply s.compress.project _ rfl
  intro x m
  have v : a (site p x) = true := placed_live s m
  rw [s.pins.labels]
  simp [unglued,v]

end Reach.Bay
