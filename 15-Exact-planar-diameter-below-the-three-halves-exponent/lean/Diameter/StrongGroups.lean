module

public import Diameter.FinishOrder

@[expose] public section

/-!
# Extracting strong components in topological order

Visited vertices are closed under predecessors. Each new search on
the transposed graph preserves this closure.
-/

namespace Diameter.Strong

open Planar.QCircuit Planar.Credit

variable {V : Type} {n k : Nat} {I : Index V n} {a : V → List V}
  {s t u : Marks} {xs ys zs : List V} {x y : V} {j : Nat}

variable {b : V → List V}

def Transpose (a b : V → List V) := ∀ u v, v ∈ b u ↔ u ∈ a v

theorem Reach.back (e : Transpose a b) (p : Reach b x y) : Reach a y x :=
  p (fun z => Reach a z x) (.id _) fun u h v m => (Reach.edge ((e u v).mp m)).trans h

structure Labeled (I : Index V n) (a : V → List V) (s : Marks) (j : Nat) : Prop where
  bounded : ∀ x i, color I s x = some i → i < j
  dense : ∀ i, i < j → ∃ x, color I s x = some i
  mono : ∀ x y, y ∈ a x → ∀ i, color I s y = some i →
    ∃ l, color I s x = some l ∧ l ≤ i
  same : ∀ x y i, color I s x = some i → color I s y = some i → Reach a x y

theorem initial (I : Index V n) (a : V → List V) : Labeled I a .empty 0 := by
  constructor <;> simp [color,Trie.key_empty]

theorem Labeled.openSet (h : Labeled I a s j) (m : color I s x = none)
    (e : y ∈ a x) : color I s y = none := by
  cases eq : color I s y with
  | none => rfl
  | some i =>
    obtain ⟨_,r,_⟩ := h.mono _ _ e _ eq
    rw [m] at r;contradiction

theorem Trace.changed (h : Trace I b j s [x] t ys) (p : color I s x = none) :
    x ∈ ys := Classical.byContradiction fun n =>
  h.covered (List.mem_singleton_self _) ((h.old n).trans p)

theorem Trace.origin (h : Trace I b j s [x] t ys) (m : y ∈ ys) : Reach b x y := by
  obtain ⟨u,r,q⟩ := h.reaches m
  rwa [List.mem_singleton.mp r] at q

theorem pull (e : Transpose a b) (l : Labeled I a s j) (p : color I s x = none)
    (h : Trace I b j s [x] t ys) : Attracts a (fun y => y ∈ ys) x := by
  intro C step y q c
  have r := h.origin q
  let Q (z : V) := color I s z = none → z ∈ ys ∧ (C z → C x)
  have init : Q x := fun _ => ⟨h.changed p,id⟩
  have move (u) (hu : Q u) (v) (m : v ∈ b u) : Q v := by
    intro fr
    have adj := (e u v).mp m
    obtain ⟨d,k⟩ := hu (l.openSet fr adj)
    have mem : v ∈ ys := Classical.byContradiction fun n =>
      h.closed d m ((h.old n).trans fr)
    exact ⟨mem,fun fv => k (step v mem fv u adj d)⟩
  exact (r Q init move (h.new q).1).2 c

theorem Trace.original (h : Trace I b j s [x] t ys) {i : Nat} {v : V}
    (p : color I s v = some i) : color I t v = some i := by
  have n : v ∉ ys := fun q => by have := p.symm.trans (h.new q).1; contradiction
  exact (h.old n).trans p

theorem extend (e : Transpose a b) (l : Labeled I a s j) (p : color I s x = none)
    (h : Trace I b j s [x] t ys) (good : Good a (x::xs))
    (sub : ∀ y, color I s y = none → y ∈ x::xs) : Labeled I a t (j+1) := by
  have forward (v) (m : v ∈ ys) : Reach a x v :=
    good _ x (.here (h.changed p)) (fun z m => sub z (h.new m).1) (pull e l p h) v m
  have atOld (v i) (lo : i < j) (q : color I t v = some i) :
      color I s v = some i := by
    rcases h.status v with ⟨_,_,u⟩|⟨_,r⟩
    · have := Option.some.inj (q.symm.trans u);omega
    exact r.symm.trans q
  have atNew (v) (q : color I t v = some j) : v ∈ ys :=
    Classical.byContradiction fun n =>
      Nat.lt_irrefl _ (l.bounded _ _ ((h.old n).symm.trans q))
  have cap (v i) (q : color I t v = some i) : i ≤ j := by
    rcases h.status v with ⟨_,_,u⟩|⟨_,r⟩
    · exact Nat.le_of_eq (Option.some.inj (q.symm.trans u))
    exact Nat.le_of_lt (l.bounded _ _ (r.symm.trans q))
  refine ⟨fun v i q => Nat.lt_succ_of_le (cap v i q),?_,?_,?_⟩
  · intro i lt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|small
    · exact ⟨_,(h.new (h.changed p)).2⟩
    obtain ⟨v,q⟩ := l.dense i small
    exact ⟨_,h.original q⟩
  · intro v w m i q
    rcases Nat.eq_or_lt_of_le (cap _ _ q) with rfl|sm
    · have nz := h.closed (atNew w q) ((e w v).mpr m)
      cases r : color I t v with
      | none => contradiction
      | some k => exact ⟨k,rfl,cap _ _ r⟩
    obtain ⟨k,r,lo⟩ := l.mono v w m _ (atOld _ _ sm q)
    exact ⟨_,h.original r,lo⟩
  intro v w i q r
  rcases Nat.eq_or_lt_of_le (cap _ _ q) with rfl|sm
  · exact ((h.origin (atNew v q)).back e).trans (forward w (atNew w r))
  exact l.same _ _ _ (atOld _ _ sm q) (atOld _ _ sm r)

end Diameter.Strong
