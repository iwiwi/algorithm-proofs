module
public import Reach.PlanarExcluded

@[expose] public section

/-! A non-loop step out of any labeled vertex has its dart in the same component. Loops require no edges in the representation. -/
namespace Reach.Planarity
open Flux
variable {V F E I : Type} {p : Ends V E} {d : Ends F E} {q : Ends I E}
  {L A B C : List E} {U : List V} {W : List F} {X : List I}
  {e a b : E} {x y : V} {i j : I} {r : Nat}
open Pairs Tape Wagner
variable {n : Nat} {X : Model.Graph n} {L : List (Raw n)} {a b : Raw n}
  {x y : Fin n}

theorem unique_name (l : (L.flatMap Raw.names).Nodup)
    (u : a ∈ L) (v : b ∈ L) (m : x ∈ a.names) (w : x ∈ b.names) : a = b := by
  induction L with
  | nil => contradiction
  | cons c L ih =>
    obtain ⟨_,t,h⟩ := List.nodup_append.mp (by rw [List.flatMap_cons] at l; exact l :
      (c.names ++ L.flatMap Raw.names).Nodup)
    rcases List.mem_cons.mp u with rfl|u' <;> rcases List.mem_cons.mp v with rfl|v'
    · rfl
    · exact (h _ m _ (List.mem_flatMap.mpr ⟨_,v',w⟩) rfl).elim
    · exact (h _ w _ (List.mem_flatMap.mpr ⟨_,u',m⟩) rfl).elim
    exact ih t u' v'

structure Covered (X : Model.Graph n) (L : List (Raw n)) : Prop where
  names : (L.flatMap Raw.names).Nodup
  lift : ∀ x y, x ≠ y → Model.undirected X x y → ∃ a ∈ L, a.arc x y

theorem named (a : Raw n) (u : a.V) : a.label u ∈ a.names :=
  List.mem_map_of_mem (a.sphere.vertices.all u)

namespace Covered
variable (g : Covered X L) (k : a ∈ L)
include g k

theorem follow (u : a.V) (e : Model.undirected X (a.label u) y) (t : a.label u ≠ y) :
    ∃ v : a.V, a.label v = y ∧ whole a.p a.L u v := by
  obtain ⟨b,j,s,m,l⟩ := g.lift _ _ t e
  have h := unique_name g.names k j (named a u) (m ▸ named b (site b.p s))
  subst b
  refine ⟨_,l,s.1,a.all _,?_⟩
  have w := a.inject m
  rw [←w]
  rcases s with ⟨v,_|_⟩ <;> simp [joins,site,twin]

theorem trace {B : PredV (Fin n)} {v : a.V} (r : Within (Model.undirected X) B x y)
    (j : a.label v = x) :
    ∃ u, a.label u = y ∧ Within (whole a.p a.L) (fun z => B (a.label z)) v u := by
  induction r with
  | nil => exact ⟨_,j,.nil⟩
  | @step t z _ e ih =>
    obtain ⟨s,p,w⟩ := ih
    by_cases h : t = z
    · exact ⟨_,p.trans h,w⟩
    obtain ⟨o,f,l⟩ := g.follow k s (p.symm ▸ e.2.2) (p.symm ▸ h)
    exact ⟨_,f,w.step ⟨by simpa only [p] using e.1,by simpa only [f] using e.2.1,l⟩⟩
end Covered

end Reach.Planarity
