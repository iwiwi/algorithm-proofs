module

public import Diameter.Rotation.QZone

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  {P : V → Prop} {Q : F → Prop} {d e : D} {a : A.Tree} {b : (A.mirror face).Tree}

def Allowed (A : Layout V D) (P : V → Prop) (d e : D) := A.Edge e d ∨ ¬A.Cut P e

theorem allowed_sym (ok : A.Valid face) (P : V → Prop) (d) : A.Sym (A.Allowed P d) := by
  intro e
  have step : ∀ x, A.Allowed P d x → A.Allowed P d (A.rev x) := by
    rintro x (hit|quiet)
    · exact .inl (hit.rep ok)
    · exact .inr (fun h => quiet (by have := h.turn ok; rwa [ok.dual] at this))
  exact ⟨step e,fun p => by have := step _ p; rwa [ok.dual] at this⟩

theorem Bond.one_edge (ok : A.Valid face) (w : A.Bond P) (hit : A.Cut P d) :
    A.Spans (A.Allowed P d) := by
  intro L step x y start
  have agree (e) (he : A.Allowed P d e) : L (A.vertex e) = L (A.End e) := by
    apply propext
    refine ⟨step e he,?_⟩
    have z := step _ ((allowed_sym ok P d e).mp he)
    rwa [ok.dual] at z
  have p : A.Inside P L :=
    fun e hx hy => agree _ (.inr fun ne => ne (propext (by simp [hx,hy])))
  have q : A.Inside (Neg P) L :=
    fun e hx hy => agree _ (.inr fun ne => ne (propext (by simp [Neg] at hx hy; simp [hx,hy])))
  have same : ∀ u, L u = L (A.vertex d) := by
    intro u
    have in_out := hit.diff
    by_cases l : P u <;> by_cases m : P (A.vertex d)
    · exact w.yes L p _ _ l m
    · have r := Classical.byContradiction (fun h => m (in_out.mpr h))
      exact (w.yes L p _ _ l r).trans (agree d (.inl (.inl rfl))).symm
    · exact (w.no L q _ _ l (in_out.mp m)).trans (agree d (.inl (.inl rfl))).symm
    · exact w.no L q _ _ l m
  exact Eq.mp ((same x).trans (same y).symm) start

theorem dual_pair (G : A.Sphere face n h f) (b : (A.mirror face).Tree) (root : V) :
    ∃ a : A.Tree, a.root = root ∧ Pair a b := by
  have s := b.co_span G.toValid.mirror G.darts
  rw [twice G.toValid] at s
  have sym : A.Sym b.outside := b.sym_out
  obtain ⟨a,r,sub,_⟩ := bfs G.toValid s sym root
  exact ⟨a,r,pair G (fun d h e => sub d e h)⟩

theorem Bond.pair (G : A.Sphere face n h f) (w : (A.mirror face).Bond Q)
    (hit : A.Cross face Q d) :
    ∃ a : A.Tree, ∃ b : (A.mirror face).Tree,
      Pair a b ∧ ∀ e, b.on e → A.Cross face Q e → A.Edge e d := by
  obtain ⟨b,_,sub,_⟩ := bfs G.toValid.mirror (w.one_edge G.toValid.mirror hit)
    (allowed_sym G.toValid.mirror _ _) (face d)
  obtain ⟨a,_,ab⟩ := dual_pair G b (A.vertex d)
  exact ⟨a,b,ab,fun e h t => (sub e h).resolve_right (fun ne => ne t)⟩

theorem Pair.trace (ab : Pair a b) (ok : A.Valid face) (I : Index D h)
    (hit : A.Cross face Q d) (one : ∀ i, b.on i → A.Cross face Q i → A.Edge i d)
    {x : V} (nx : x ≠ a.root) :
    A.Cross face Q (a.pick x) ↔ a.Under x (A.vertex d) ≠ a.Under x (A.End d) := by
  have h (i) (p : a.Under x (A.vertex i) ≠ a.Under x (A.End i))
      (q : A.Cross face Q i) : A.Edge i (a.pick x) ∨ A.Edge i d := by
    rcases ab.cover i with u|u
    · exact .inl ((a.separate nx u).mp p)
    · exact .inr (one _ u q)
  constructor
  · intro hy
    obtain ⟨i,p,q,ne⟩ := another ok I (a.enter nx) hy
    rcases (h i p q).resolve_left ne with rfl|rfl
    · exact p
    · rw [End,ok.dual] at p
      exact Ne.symm p
  · intro hx
    obtain ⟨i,p,q,ne⟩ := another ok I hx hit
    rcases (h i p q).resolve_right ne with rfl|rfl
    · exact q
    · have t := q.turn ok
      rwa [ok.dual] at t

variable {R : Type}

theorem Tree.Under.transport {x y z : V} (c : V → R) (_ne : x ≠ a.root) (h : a.Under x y)
    (out : ¬a.Under x z)
    (step : ∀ v, v ≠ a.root → a.Under v y → ¬a.Under v z → c v = c (a.parent v)) :
    c x = c y := by
  induction h with
  | self => rfl
  | child u nu p ih =>
    have lost : ¬a.Under u z := fun t => out ((Tree.Under.child _ nu p).trans t)
    have v := ih (fun w nw m n => step w nw (.child _ nu m) n)
    exact v.trans (step _ nu .self lost).symm

theorem Bond.support (G : A.Sphere face n h f) (w : (A.mirror face).Bond Q)
    (c : V → R) (eq : ∀ i, A.Cross face Q i → c (A.vertex i) = c (A.End i))
    (hit : A.Cross face Q d) (v : A.Cross face Q e) :
    c (A.vertex d) = c (A.vertex e) := by
  obtain ⟨a,b,ab,one⟩ := w.pair G hit
  have path {x} (ne : x ≠ a.root) (p : A.Cross face Q (a.pick x)) :
      c x = c (A.vertex d) := by
    have change := (ab.trace G.toValid G.darts hit one ne).mp p
    have step (y) (ny : y ≠ a.root) (h : a.Under y (A.vertex d) ≠ a.Under y (A.End d)) :
        c y = c (a.parent y) := by
      have := eq _ ((ab.trace G.toValid G.darts hit one ny).mpr h)
      rwa [a.origin] at this
    by_cases t : a.Under x (A.vertex d)
    · have outside : ¬a.Under x (A.End d) := fun s => change (propext (by simp [s,t]))
      exact t.transport c ne outside (fun y ny h g => step _ ny (fun q => g (Eq.mp q h)))
    · have u : a.Under x (A.End d) := Classical.byContradiction fun g =>
        change (propext (by simp [g,t]))
      exact (u.transport c ne t (fun _ ny h g =>
        step _ ny (fun q => g (Eq.mpr q h)))).trans (eq _ hit).symm
  rcases ab.cover e with t|t
  · rcases t with u|u
    · exact (path u.1 (by rwa [u.2])).symm
    · have h := path u.1 (by rw [u.2]; exact v.turn G.toValid)
      exact h.symm.trans (eq e v).symm
  · rcases one e t v with rfl|rfl
    · rfl
    · exact eq d hit

end Planar.QCircuit.Layout
