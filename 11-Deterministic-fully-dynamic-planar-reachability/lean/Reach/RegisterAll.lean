module
public import Reach.PoolsOf

@[expose] public section

/-! A collection contains actual saved records and query proofs,
one per logical component with at least one edge. It exports the
logical and physical banks needed by the next operation. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports
variable {V E : Type} [DecidableEq V] {p : Ends V E} {U : List V}
  {N : V → Nat} {S : PredV E} {s z z' : Live E} {A B C : V → VertexTree V}
  {next : Live E → Operation E → Live E} {inv : Live E → Prop}
  {step : Live E → (V → VertexTree V) → Operation E → V → VertexTree V}
  {n i j k b : Nat} {D : PredV Nat} {bank old : Cache} {scope : Signal Nat}
  {c : Component n} {ι : c.ports → V} {η : c.f.Edge → E}
variable {g : Group n V E} {G H : List (Group n V E)}
    {o a u : Cache} {pay time work : Nat}

def loaded (N : V → Nat) (B : V → VertexTree V) (g : Group n V E)
    (v : g.c.Tree) (a : g.c.Alloc) (z : g.c.Saved v a) :=
  g.c.Ready v a z 31 ∧ v.height+1 ≤ 31*scale (6*n) 1 ∧
    ∀ x, g.c.shape v = render N (B (g.port x))

inductive Collection (N : V → Nat) (B : V → VertexTree V) (bank : Cache) :
    List (Group n V E) → Cache → Cache → Nat → Nat → Nat → Prop where
  | empty : Collection N B bank [] EmptyCache EmptyCache 0 0 0
  | add {g : Group n V E} {G : List (Group n V E)} {v : g.c.Tree} {a : g.c.Alloc}
      (l : g.c.Saved v a) {o u : Cache} {pay time work x y : Nat} :
      loaded N B g v a l → spent g.c v a l bank x y →
      Collection N B bank G o u pay work time →
      Collection N B bank (g::G) (combined (g.c.trace v) o) (combined l.info.bank u)
        (l.info.payload+l.info.nodes+pay) (x+work) (y+time)

namespace Collection
variable (h : Collection N B o G old bank pay work time)
include h

theorem compatible (d : clean G) (z : ∀ g, g ∈ G → changesAt g.c c D) :
    Component.Compatible c D (zone G) old bank := by
  induction h with
  | empty => exact .empty
  | @add g G v a l _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨t,w⟩ := z g (.head _)
    exact .both (.one l w) (ih d.2 (fun x m => z x (.tail _ m))) d.1

theorem stored_at (m : g ∈ G) (x : g.c.ports) :
    cached old (render N (B (g.port x))) := by
  induction h with
  | empty => contradiction
  | @add f G v a l _ _ _ _ _ _ _ b _ _ ih =>
    rcases List.mem_cons.mp m with rfl|u
    · rw [← b.2.2 x]
      exact cache_or.mpr (.inl (Layout.stored.mpr (Layout.top _)))
    exact cache_or.mpr (.inr (ih u))

theorem banked (cover : ∀ e, s.tree e → s.live e) (t : tracks p U s.tree B) (d : Draw p N s G) :
    SavedRoots N B old := by
  obtain ⟨L,P,eq,hist⟩ := t
  have cr := roots P hist
  intro x
  cases r : B x with
  | leaf v => exact .inr ⟨_,rfl⟩
  | fork a c =>
    left
    have u := cr.genuine x
    have v := cr.valid x
    rw [r,genuine] at u
    rw [r,VertexTree.valid] at v
    obtain ⟨e,m,l,_⟩ := u.1
    have z : cell B x (p e).1 = true := by rw [cell,r]; exact v.1.subset _ _ l
    have b : s.tree e := eq.symm ▸ m
    obtain ⟨g,l,i,eq'⟩ := d.active _ (cover _ b)
    have ends : p e = relabel g.c.support g.port i :=
      eq' ▸ (d.atGroup g l).image.ends i
    have t := h.stored_at l (g.c.support i).1
    rw [ends,relabel] at z
    rw [cr.same _ _ z] at t
    rw [← r]; exact t

end Collection
end Reach.Pairs
