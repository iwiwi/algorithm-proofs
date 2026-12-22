module
public import Reach.ApexOwners

@[expose] public section

/-! No forbidden minor can be introduced by tying distinct components to a fresh vertex, once each. -/
namespace Reach.Apex
open Wagner
variable {V I : Type} {G H : Rel V} {F : Rel I} {x y z h t : V}
  {A B P : PredV V} {c : V → V} {b : I → PredV V} {i j k : I}

namespace Star
variable (w : Star H G c h)
include w

theorem all_inside (f : Stable F) (g : ∀ j, connected H (b j))
    (d : ∀ j k x, b j x → b k x → j = k)
    (e : ∀ j k, F j k → Touch H (b j) (b k)) (m : ∀ j, j ≠ i → ¬b j h) :
    ∃ t, ∀ j, ∃ x, cut (b j) (set c h t) x := by
  obtain ⟨j,k,r,a,l⟩ := f.2.1 i
  have u : j ≠ i := fun h => f.1 i (h ▸ a)
  have v : k ≠ i := fun h => f.1 i (h ▸ l)
  obtain ⟨x,y,ax,by',xy⟩ := e _ _ a
  have s (z) (z0 : z ≠ i) (x) (q : b z x) : set c h (c y) x :=
    ⟨fun t => m _ z0 (t ▸ q),w.uniform f g e m z0 u q by'⟩
  refine ⟨c y,fun z => ?_⟩
  by_cases hz : z = i
  · subst z
    by_cases b1 : set c h (c y) x
    · exact ⟨_,ax,b1⟩
    obtain ⟨p,q,ap,bq,hp⟩ := e _ _ l
    by_cases b2 : set c h (c y) p
    · exact ⟨_,ap,b2⟩
    have h1 := (w.petal (c y)).unique _ _ (w.sym xy) (s _ u _ by') b1
    have h2 := (w.petal (c y)).unique _ _ (w.sym hp) (s _ v _ bq) b2
    exact (r (d _ _ (c y) (h1 ▸ by') (h2 ▸ bq))).elim
  obtain ⟨t,q⟩ := (g z).1
  exact ⟨_,q,s _ hz _ q⟩

theorem restrict [Nonempty I] (f : Stable F) (a : minor F H) : minor F G := by
  obtain ⟨b,g,d,e⟩ := a
  have u : ∃ i, ∀ j, j ≠ i → ¬ b j h := by
    by_cases m : ∃ i, b i h
    · obtain ⟨i,t⟩ := m
      exact ⟨i,fun j n s => n (d j i h s t)⟩
    exact ⟨Classical.choice inferInstance,fun _ _ t => m ⟨_,t⟩⟩
  obtain ⟨i,m⟩ := u
  obtain ⟨t,l⟩ := w.all_inside f g d e m
  have z := w.petal t
  refine ⟨fun j => cut (b j) (set c h t),fun j => z.connected_cut (g j) (l j),
    fun _ _ _ u v => d _ _ _ u.1 v.1,fun j k r => ?_⟩
  exact z.touches (g j) (g k) (l j) (l k) (fun _ x y =>
    f.1 k ((d _ _ _ x y) ▸ r)) (e _ _ r)

theorem promise (p : allowed G) : allowed H :=
  ⟨fun a => p.1 (w.restrict stable5 a),fun b => p.2 (w.restrict stable33 b)⟩
end Star

end Reach.Apex
