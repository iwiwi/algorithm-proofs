module

public import Diameter.Aligned

@[expose] public section

/-!
# Mapping strings to compact identifiers

A dictionary has one representative per distinct string. Its order
is certified by the run scan. Every lookup is paid for before the
identifier table is stored.
-/

namespace Diameter.Names

open Planar.QCircuit Envelope

variable {X : Type} {f : X → Nat → Int} {p : Sort.Compare X}
  {n m d k : Nat} {I : Index X n} {xs : List X}

def atIdx (a : Array X) (x : X) (i : Nat) := a[i]?.getD x

def tag (p : Sort.Compare X) (a : Array X) (x : X) : Meter Nat :=
  let z := bisect (fun i => (p (atIdx a x i) x).add 2) 0 a.size
  ⟨z.out-1,z.work+2⟩

def strict (f : X → Nat → Int) (m : Nat) (x y : X) :=
  Lex f m 0 x y ∧ ¬Lex f m 0 y x

structure Representatives (f : X → Nat → Int) (m : Nat) (xs : List X) : Prop where
  covered : ∀ x, ∃ y ∈ xs, Lex f m 0 x y ∧ Lex f m 0 y x
  ordered : xs.Pairwise (strict f m)

variable (h : Representatives f m xs)
include h

theorem unique {i j : Nat} (u : i < xs.length) (v : j < xs.length) (lt : i < j) :
    strict f m xs[i] xs[j] := List.pairwise_iff_getElem.mp h.ordered i j u v lt

theorem distinct :
    xs.Pairwise (fun x y => ∃ i, i < m ∧ f x i ≠ f y i) := by
  apply h.ordered.imp
  intro a b u
  obtain ⟨j,r,y⟩ := Lex.differs u.2
  exact ⟨j,r,Ne.symm y⟩

theorem size (I : Index X n) : xs.length ≤ n := by
  have nd := distinct h
  have nd' : xs.Nodup := nd.imp (by rintro x y ⟨i,_,ne⟩ e;exact ne (congrArg (fun z => f z i) e))
  have bound := le_subset (ys:=I.list) nd' (fun {_} _ => I.all _)
  rwa [I.length] at bound

theorem tag_spec (ok : Sort.Ordered p (Lex f m 0) I.list d)
    (cap : n < 2^k) (x : X) :
    let z := tag p xs.toArray x
    (∃ a : z.out < xs.length, ∀ j, j < m → f x j = f xs[z.out] j) ∧
    z.work ≤ 1+(d+2+1)*k+2 := by
  obtain ⟨y,mem,l,r⟩ := h.covered x
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp mem
  subst y
  have iff (j : Nat) (hj : j < xs.length) : Lex f m 0 xs[j] x ↔ j < i+1 := by
    constructor
    · intro good
      exact Nat.lt_succ_of_le (Nat.le_of_not_gt
        (fun g => (unique h hi hj g).2 (good.trans l)))
    intro lt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|lt
    · subst j; exact r
    exact (unique h hj hi lt).1.trans r
  have top : xs.toArray.size < 2^k := by
    rw [List.size_toArray]
    exact Nat.lt_of_le_of_lt (size h I) cap
  obtain ⟨hit,w⟩ := bisect_spec (p:=fun j => (p (atIdx xs.toArray x j) x).add 2)
    (fee:=d+2) top (Nat.zero_le (i+1)) (by simp;omega) (by
      intro j _ endAt
      have hj : j < xs.length := by simpa using endAt
      have a : atIdx xs.toArray x j = xs[j] := by simp [atIdx,hj]
      rw [a]
      obtain ⟨b,c⟩ := ok.correct _ (I.all _) _ (I.all _)
      exact ⟨b.trans (iff j hj),by rw [Meter.add_work]; omega⟩)
  refine ⟨?_,Nat.add_le_add_right w _⟩
  unfold tag
  dsimp only
  rw [hit,Nat.add_sub_cancel]
  exact ⟨hi,fun j b => l.eq r j b⟩

omit h in
theorem collect (ok : Sort.Ordered p (Lex f m 0) I.list d) :
    let z := Runs.name p I.list
    Representatives f m (z.out.map Prod.fst) ∧ z.work ≤ Runs.bill d n := by
  obtain ⟨ys,q,a,b⟩ := Runs.name_spec ok
  rw [I.length] at b
  refine ⟨⟨fun x => a.cover (fun y _ => Lex.self _ _ _ y) (q.symm.subset (I.all x)),?_⟩,b⟩
  exact List.pairwise_map.mpr a.order

end Diameter.Names
