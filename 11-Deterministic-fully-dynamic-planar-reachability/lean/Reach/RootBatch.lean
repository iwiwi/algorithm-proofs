module
public import Reach.RootAtlas

@[expose] public section

/-! Index preparation and the last scan. No query of a face or rotation oracle is used. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {A B : I → State} {Z : I → Call} {U : I → Nat} {G : I → Wave.Arcs}
  {W : I → List Nat} {D : I → Tree LR.Key}

variable {T : I → Tree Nat} {k : I → Rank} {S : I → Circles.Tables Call}

def FastRank (Γ : Env I) (k : I → Rank) :=
  ∀ {J : Type} (Δ : Env J) (π : J → I) (x y : J → Nat), Link Γ Δ π →
    Quick Δ x → Quick Δ y → Quick Δ (fun j => k (π j) (x j) (y j))

theorem FastRank.lift (h : FastRank Γ k) (p : Link Γ Δ π) :
    FastRank Δ (fun j => k (π j)) :=
  fun _ _ _ _ t => h _ _ _ _ (p.compose t)

theorem proper_fast (z : Quick Γ Z) : Quick Γ (fun i => proper (Z i)) :=
  (z.first.eqNat z.second).neg

theorem quick_row (t : Quick Γ T) (h : FastRank Γ k) (z : Quick Γ Z) :
    Quick Γ (fun i => record (T i) (k i) (Z i)) :=
  (t.lookup z.first (constant _ 0)).pair ((h _ id _ _ (Link.same _) z.first z.second).pair z)

theorem make_circles (e : Quick Γ G) (t : Quick Γ T) (h : FastRank Γ k) :
    Makes Γ (fun i => circles (G i) (T i) (k i)) (fun i => (G i).length) := by
  apply (e.chooseMap (p:=fun _ => proper) (m:=fun i => record (T i) (k i))
    (fun _ _ _ _ _ q => proper_fast q)
    (fun _ _ _ p _ q => quick_row (p.get t) (h.lift p) q)).join
  intro J Δ π p z
  exact (Circles.prepare z).relax
    (by intro j; rw [List.length_map]; exact List.length_filter_le ..)

theorem quick_invol (a : Quick Γ A) (z : Quick Γ Z) :
    Quick Γ (fun i => invol (A i) (Z i)) :=
  (((readPar a z.first).eqNat z.second).orElse ((readPar a z.second).eqNat z.first)).ifTrue
    (z.second.pair z.first) z

theorem quick_change (a : Quick Γ A) (t : Quick Γ T) (h : FastRank Γ k)
    (u : Quick Γ S) (z : Quick Γ Z) :
    Quick Γ (fun i => change (A i) (readNext (T i) (k i) (S i)) (Z i)) :=
  (z.first.code z.second).pair (Circles.follow u (quick_row t @h (quick_invol a z)))

theorem make_rotations (a : Quick Γ A) (e : Quick Γ G) (t : Quick Γ T) (h : FastRank Γ k) :
    Makes Γ (fun i => rotations (A i) (G i) (successor (G i) (T i) (k i)))
      (fun i => (G i).length) := by
  apply (make_circles e t @h).join
  intro J Δ π p s
  apply ((p.get e).chooseMap (p:=fun _ => proper)
    (m:=fun j => change (A (π j)) (successor (G (π j)) (T (π j)) (k (π j))))
    (fun _ _ _ _ _ q => proper_fast q)
    (fun _ _ _ w _ q => quick_change (w.get (p.get a)) (w.get (p.get t))
      (h.lift (p.compose w)) (w.get s) q)).join
  intro K Ω ρ l u
  exact u.table.relax (by intro i; rw [List.length_map]; exact List.length_filter_le ..)

end Reach.DF
