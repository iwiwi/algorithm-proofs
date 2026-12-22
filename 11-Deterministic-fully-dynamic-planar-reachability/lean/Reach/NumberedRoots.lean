module
public import Reach.NumberedBand

@[expose] public section

/-! Horizontal components and their representatives, including isolated faces. The exported fixed-point test only reads the DFS parent. -/
namespace Reach.Cotree
open Flux Portal Alg Word
variable {V P E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r x y z : V} {e b : E} {U : List P} {W : List V} {v : V → Nat} {u : E → Nat}
  {i j k m n R : Nat}

def isRoot (A : DF.State) (x : Nat) := decide (DF.par A x = x)

structure Rooted (v : V → Nat) (A : DF.State) (f : V → V) : Prop where
  root : ∀ x, DF.Root A (v (f x))
  into : ∀ x, DF.anc A (v (f x)) (v x)

variable {G : Items} {A : DF.State} {f : V → V}

theorem Image.rooted (c : Image d L v u G) (w : Universe W) :
    ∃ f : V → V, Rooted v (horiz G (W.map v)) f := by
  obtain ⟨f,q⟩ := Classical.axiomOfChoice (c.roots w)
  exact ⟨f,fun x => (q x).1,fun x => (q x).2⟩

namespace Rooted
variable (t : Rooted v A f) (c : Image d L v u G) (g : DF.View A (erase G))
include t

theorem present (x : V) : DF.has A (v x) := (t.into x).last

include g c

theorem fixed (x : V) : isRoot A (v x) = true ↔ f x = x := by
  simp only [isRoot,decide_eq_true_eq]
  exact ⟨fun p => c.one (g.above_root ⟨t.present x,p⟩ (t.into x)),
    fun e => by simpa only [e] using (t.root x).2⟩

theorem reps : Reps (whole d L) f where
  fix x := (t.fixed c g _).mp (decide_eq_true (t.root x).2)
  path x := Flux.reverse (c.descends g.toForest (t.into x))
  same x y a := c.one (g.unique_root (t.root x) (t.root y)
    (g.closed (t.root x) (t.into x) (c.edge a)) (t.into y))

theorem step (x : V) (n : f x ≠ x) :
    ∃ y, whole d L x y ∧ DF.child A (v y) (v x) := by
  have h : DF.par A (v x) ≠ v x := fun e => n ((t.fixed c g x).mp (decide_eq_true e))
  obtain ⟨_,_,u⟩ := g.up (t.present x) h
  obtain ⟨y,z,k,i,j⟩ := c.labels u
  exact ⟨y,symmetric _ _ _ _ (c.one j ▸ k),t.present x,i.symm,
    fun e => h (i.symm.trans e)⟩

end Rooted

end Reach.Cotree
