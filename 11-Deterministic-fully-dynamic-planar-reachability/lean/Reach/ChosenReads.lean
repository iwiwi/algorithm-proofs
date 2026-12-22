module
public import Reach.ChosenProgram

@[expose] public section

/-! All selection, horizontal and vertical predicates are uniform word computations. -/
namespace Reach.Cotree
open Flux Portal Alg Word
variable {V P E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r x y z : V} {e b : E} {U : List P} {W : List V} {v : V → Nat} {u : E → Nat}
  {i j k m n R : Nat}
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {G H : I → Items} {D : I → Tree Nat} {A : I → DF.State} {W : I → List Nat}
  {x y i r : I → Nat} {a : I → Item} {t : I → Options} {b : I → Pick}

theorem fast_uses (q : Quick Γ t) (z : Quick Γ x) (k : Quick Γ y) :
    Quick Γ (fun i => uses (t i) (x i) (y i)) :=
  let w := q.bucket z
  w.isEmpty.neg.both ((w.headD (pair0 _)).second.eqNat k)

theorem fast_marked (q : Quick Γ t) (p : Quick Γ a) :
    Quick Γ (fun i => marked (t i) (a i)) :=
  (fast_uses q p.first p.second.second).orElse (fast_uses q p.second.first p.second.second)

theorem fast_tree (q : Quick Γ b) (p : Quick Γ a) :
    Quick Γ (fun i => takeTree (b i) (a i)) :=
  ((fast_marked q.first p).orElse (fast_marked q.second p)).neg

theorem fast_level (d : Quick Γ D) (p : Quick Γ x) :
    Quick Γ (fun i => Distance.level (D i) (x i)) :=
  d.lookup p (constant _ 0)

theorem fast_parent (w : Quick Γ A) (p : Quick Γ x) (q : Quick Γ y) :
    Quick Γ (fun i => parent (A i) (x i) (y i)) :=
  ((DF.readPar w p).eqNat q).both (p.eqNat q).neg

theorem fast_prior (d : Quick Γ D) (w : Quick Γ A) (p : Quick Γ x) (q : Quick Γ y) :
    Quick Γ (fun i => prior (D i) (A i) (x i) (y i)) :=
  ((DF.readPar w p).eqNat p).both ((fast_level d q).succ.eqNat (fast_level d p))

theorem make_band (d : Quick Γ D) (p : Quick Γ r) (q : Quick Γ i) (g : Quick Γ G) :
    Makes Γ (fun j => band (D j) (r j) (i j) (G j)) (fun j => (G j).length) :=
  g.filter (m:=fun j => equalTest (D j) (r j) (i j)) (by
    intro J Δ π a f m z
    have k := f.get d
    have u := fast_level k z.first
    exact ((u.mod (f.get p)).eqNat (f.get q)).both (u.eqNat (fast_level k z.second.first)))

theorem make_erase (g : Quick Γ G) :
    Makes Γ (fun i => erase (G i)) (fun i => (G i).length) :=
  g.map (m:=fun _ (a : Item) => (a.1,a.2.1)) (fun _ _ _ _ _ z => z.first.pair z.second.first)

theorem make_options {h : I → Nat → Nat → Bool} (g : Quick Γ G)
    (fast : ∀ {J : Type} (Δ : Env J) (π : J → I) (x y : J → Nat), Link Γ Δ π →
      Quick Δ x → Quick Δ y → Quick Δ (fun j => h (π j) (x j) (y j))) :
    Makes Γ (fun i => options (G i) (h i)) (fun i => (G i).length) := by
  apply (g.filter (m:=fun i a => h i a.1 a.2.1)
    (fun _ _ _ p _ z => fast _ _ _ _ p z.first z.second.first)).join
  intro J Δ π p w
  exact w.group.relax fun _ => List.length_filter_le ..

end Reach.Cotree
