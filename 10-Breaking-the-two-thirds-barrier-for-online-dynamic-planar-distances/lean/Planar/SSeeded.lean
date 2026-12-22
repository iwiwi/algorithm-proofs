module
public import Planar.SMulti

@[expose] public section

namespace Planar.SCPU
open QFast QSettle QCircuit Cell
open scoped Classical

variable {V E : Type} {δ : V → Nat} {P : QSettle.Problem V E} {r : Labels V}
    {x y : V} {a c : Nat}

structure Seeded (P : QSettle.Problem V E) (δ : V → Nat) : Prop where
  valid : ∀ x c, P.active x → P.seed x c → δ x ≤ c
  edge : ∀ e, δ (P.graph.head e) ≤ δ (P.graph.tail e) + P.cost e
  tail : ∀ e, P.active (P.graph.tail e)
  head : ∀ e, P.active (P.graph.head e)
  path : ∀ x, P.active x → ∃ v b t, P.active v ∧ P.seed v b ∧
    Walk P.graph P.cost v x t ∧ b+t = δ x

theorem Seeded.cross (t : Seeded P δ) (h : Sound P δ r)
    (walk : Walk P.graph P.cost x y c) (u : pending P r y)
    (atX : r x = some (δ x)) : ∃ v b, offer P r v b ∧ b ≤ δ x+c := by
  induction walk with
  | nil => rw [u.2] at atX;contradiction
  | @cons y d e w ih =>
    cases m : r (P.graph.head e) with
    | none =>
      exact ⟨_,_,⟨⟨t.head _,m⟩,.inr ⟨e,_,rfl,atX,rfl⟩⟩,by omega⟩
    | some b =>
      obtain ⟨z,l,o,k⟩ := ih u (m.trans (congrArg some (h _ _ m).2.symm))
      exact ⟨z,l,o,by have := t.edge e;omega⟩

theorem Seeded.validSearch (t : Seeded P δ) : SearchProof P δ := by
  constructor
  · rintro r x b u ⟨p,z|⟨e,a,rfl,w,rfl⟩⟩
    · exact t.valid _ _ p.1 z
    · rw [←(u _ _ w).2];exact t.edge _
  · intro r x u p
    obtain ⟨s,b,k,a,z,w,l⟩ := t.path x p.1
    cases m : r s with
    | none => exact ⟨_,_,⟨⟨a,m⟩,.inl z⟩,by omega⟩
    | some y =>
      obtain ⟨q,n,o,e⟩ := t.cross u w p (m.trans (congrArg some (u _ _ m).2.symm))
      exact ⟨q,n,o,by have := t.valid _ _ a z;omega⟩

namespace Minimum
variable {A : Type} (L : List A) (w : A → Nat)

def good (k) := (∃ x ∈ L, w x = k) ∧ ∀ x ∈ L, k ≤ w x

theorem found (h : L ≠ []) : ∃ k, good L w k := by
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨z,t,u⟩ := least_witness (fun k => ∃ a ∈ L, w a = k) (show ∃ y ∈ L, w y = w x from ⟨x,m,rfl⟩)
  exact ⟨z,t,fun a h => u _ ⟨a,h,rfl⟩⟩

noncomputable def value := if h : L ≠ [] then (found L w h).choose else 0

theorem best (h : L ≠ []) : good L w (value L w) := by
  rw [value,dite_eq_left h];exact (found L w h).choose_spec

theorem le (x : A) (m : x ∈ L) : value L w ≤ w x := (best L w (List.ne_nil_of_mem m)).2 x m

end Minimum

namespace Deck
open QPiece QCircuit.Layout
variable (d : Deck) (S : d.V → Prop) (L : List d.V) (b : d.V → Nat)

noncomputable def bestAt (y) := Minimum.value L (fun x => b x + d.b.cost x y)
noncomputable def flood :=
  d.network S (d.C.visible S) (fun x z => x ∈ L ∧ b x = z)

theorem sources (h : ∀ x ∈ L, d.C.visible S x) :
    Seeds (d.flood S L b) L (fun x => some (b x)) := by
  intro x c
  change _ ↔ d.C.visible S x ∧ x ∈ L ∧ b x = c
  simp only [Option.some.injEq]
  exact ⟨fun u => ⟨h _ u.1,u⟩,And.right⟩

theorem seeded (h : ∀ x ∈ L, d.C.visible S x) (nz : L ≠ []) :
    Seeded (d.flood S L b) (d.bestAt L b) := by
  refine ⟨?_,?_,fun e => (d.C.all_visible _ _ _).mpr e.a,
    fun e => (d.C.all_visible _ _ _).mpr e.b,?_⟩
  · rintro x _ _ ⟨m,rfl⟩
    have k := Minimum.le L (fun z => b z + d.b.cost z x) x m

    rwa [show d.b.cost x x = 0 from d.b.model.E.zero _,Nat.add_zero] at k
  · intro e
    let G := d.C.union S
    obtain ⟨x,m,k⟩ := (Minimum.best L (fun z => b z+d.b.cost z (G.tail e)) nz).1
    have u := (d.forth S (h x m)).edge e
    refine Nat.le_trans (Minimum.le L (fun z => b z+d.b.cost z (G.head e)) x m) ?_
    change d.b.cost x (G.head e) ≤ d.b.cost x (G.tail e) + d.table S e at u
    change b x+d.b.cost x (G.head e) ≤ d.bestAt L b (G.tail e) + d.table S e
    change b x+d.b.cost x (G.tail e) = d.bestAt L b (G.tail e) at k
    omega
  · intro y m
    obtain ⟨x,u,k⟩ := (Minimum.best L (fun z => b z+d.b.cost z y) nz).1
    exact ⟨x,b x,_,h x u,⟨u,rfl⟩,(d.exact S (h x u) m).1,k⟩

theorem limited {B} (h : ∀ x ∈ L, b x ≤ B) (nz : L ≠ []) (y : d.V) :
    d.bestAt L b y ≤ B+d.b.capCost d.fee := by
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ nz
  exact Nat.le_trans (Minimum.le L (fun z => b z+d.b.cost z y) x m)
    (Nat.add_le_add (h x m) (d.b.maxPrice d.fee d.bd _ _))

end Deck
end Planar.SCPU
