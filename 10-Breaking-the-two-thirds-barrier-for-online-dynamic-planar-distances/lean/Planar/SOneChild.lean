module
public import Planar.SModify

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QPiece
open scoped Classical

namespace Deck
variable (d : Deck) (e : d.b.p.D) (v : Nat) (l : v ≤ d.fee)
  (p : d.Row → Prop) (s : d.V)

theorem preserve (i : d.C.I) (h : i ≠ d.C.host e)
    (same : ∀ x, p x → d.b.cost s (d.atV x) = (d.revised e v l).b.cost s (d.atV x)) :
    d.plot p s i = (d.revised e v l).plot p s i := by
  rw [d.plot_eq p s i ((d.revised e v l).rent p s i) (by
    intro y t
    simp only [Deck.rent,ite_eq_left (show (d.revised e v l).claim p i y from t)]
    obtain ⟨m,u⟩ := t
    exact (same ⟨i,y,m⟩ u).symm)]
  let f (w : d.C.D i → Nat) :=
    (Pane.mk (d.C.child i) (d.a i) d.b.pad d.b.cap ((d.C.atChild i).code d.b.c) w).grove
      ((d.revised e v l).rent p s i) (d.claim p i)
  exact congrArg f (d.C.untouched _ _ _ _ _ (Ne.symm h)).symm

theorem replace (same : ∀ x, p x → d.b.cost s (d.atV x) =
    (d.revised e v l).b.cost s (d.atV x)) :
    Trie.set (d.farm p s) (d.tag (d.C.host e)) ((d.revised e v l).plot p s (d.C.host e))
      = (d.revised e v l).farm p s :=
  sparse.edit (f:=d.plot p s) (g:=(d.revised e v l).plot p s)
    d.inj d.no_repeat (d.on_list _) (fun i _ h => d.preserve e v l p s i h same)

end Deck

namespace Ctx
variable {I : Type} {G : Ctx I} {d : I → Deck}
    {e : ∀ i, (d i).b.p.D} {v : I → Nat} {l : ∀ i, v i ≤ (d i).fee}
    {s : ∀ i, (d i).V} {p : ∀ i, (d i).Row → Prop}

theorem Issued.replace (a : G.Issued (fun i => (d i).revised (e i) (v i) (l i)) p s)
    (t : G.Tag d (fun i => (d i).C.host (e i)))
    (same : ∀ i x, p i x → (d i).b.cost (s i) ((d i).atV x) =
      ((d i).revised (e i) (v i) (l i)).b.cost (s i) ((d i).atV x))
    (b : G.Fast (fun i => (d i).farm (p i) (s i))) :
    G.Paid (fun i => ((d i).revised (e i) (v i) (l i)).farm (p i) (s i))
      (fun i => ((d i).a ((d i).C.host (e i))).marks.length) := by
  apply (a.plot (d:=fun i => (d i).revised (e i) (v i) (l i)) (j:=fun i : I => (d i).C.host (e i)) t).finish
  let g i := ((d i).revised (e i) (v i) (l i)).plot (p i) (s i) ((d i).C.host (e i))
  exact ((b.ext g).put ((Idx.ext t) g) (G.localVal g)).same
    (fun i => (d i).replace (e i) (v i) (l i) (p i) (s i) (same i))

end Ctx
end Planar.SCPU
