module
public import Two.Frontier.StartRow

@[expose] public section
namespace Two.Machine
open Cell Agenda Orchard

variable {I : Type} {D : Context I} {c : I → Zone}

def Nav.leaf (v : Nav 0 D c) (h : ∀ i, (c i).jobs≠[]) (u : ∀ i, (c i).h=0) :
    Work 2 D (fun i => firstCost (c i)) (fun i => seedlings (c i)) := by
  have z := v.spot u
  have pos (i : I) := List.length_pos_iff.mpr (h i)
  have y := z.peg v.per
  have a := z.display v.per y (fun i => Token.peg_ok (v.per.pos i) _)
    (fun _ => Token.size ..)
  have g (i : I) : grain (c i)=Token.initial (c i).P (c i).jobs (c i).jobs.length :=
    ite_eq_right (h i)
  apply Fast.freeze (a.raiseTo 2)
  intro E e t
  apply (v.atCtx e).assemble h
  · refine ⟨fun i => (complete (v.ok i)).crown.loc.left.ok 1 (Nat.le_refl _),?_,?_⟩
    · simp only [fun i => plant_leaf (u i),rootLeaf,left,g]
      exact t
    simp only [fun i => plant_leaf (u i),rootLeaf,left,g]
    have q := (z.fibre v.per).atCtx e
    exact ⟨q,Fibre.identity v.per.pos,q⟩
  · simp only [fun i => plant_leaf (u i),rootLeaf,right]
    exact unitView E _ v.per.pos
  simp only [fun i => plant_leaf (u i),rootLeaf,rest,g]
  exact (z.init v.per pos).atCtx e

/-- Only one temporal edge is live during initial construction. Its
base answer is the identity, so no scan through versions is required. -/
def Column.initialView {ζ : Nat} {P : I → Int} {H h j : I → Nat} {x : I → Ribbon}
    (v : Column 0 ζ D P H h j (fun _ => Agenda.initial) x)
    (u : Fast 0 D (fun i => visible (P i) ((x i).face 1))) :
    PublicView 0 D P (fun i => (x i).face 1) := by
  have ask : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
      ∀ {z : J → Int}, Word 0 E z → Answer 0 E (fun i => ((x (e i)).face 1).value) z := by
    intro J E e r z w
    have q := v.atCtx r
    have old := q.bounded (n:=fun _ => 0) (fun _ => Nat.zero_le _)
    have new := q.bounded (n:=fun _ => 1) (fun _ => Nat.le_refl _)
    have y := u.atCtx r
    apply new.restore q.perm old (d:=fun i => ((x (e i)).face 1).edge)
      (fun i => ((v.ok (e i)).link 1 (Nat.le_refl _) (Nat.le_refl _)).toLinks)
      (unpack y.left.left).2.1 y.right.right w
    simp only [fun i => (v.ok i).unit]
    exact ⟨w,w,w⟩
  have backwards : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
      ∀ {z : J → Int}, Word 0 E z → InverseAnswer 0 E (fun i => P (e i))
        (fun i => ((x (e i)).face 1).value) z := by
    intro J E e r z w
    have q := v.atCtx r
    have old := q.bounded (n:=fun _ => 0) (fun _ => Nat.zero_le _)
    have new := q.bounded (n:=fun _ => 1) (fun _ => Nat.le_refl _)
    have y := u.atCtx r
    apply new.decodeBack q.perm w
    apply new.turn q.perm old (d:=fun i => ((x (e i)).face 1).edge)
      (fun i => ((v.ok (e i)).link 1 (Nat.le_refl _) (Nat.le_refl _)).toLinks)
      (unpack y.left.left).2.1 y.right.right w
    simp only [fun i => (v.ok i).unit]
    have g : Word 0 E (fun i => adj (P (e i)) id (z i)) :=
      w.eq fun i => (adjIdentity (q.perm.pos i) _).symm
    exact ⟨g,g,g⟩
  have h (i : I) := ((v.ok i).ok 1 (Nat.le_refl _)).ok
  refine ⟨fun i => (v.ok i).ok _ (Nat.le_refl _),u,
    .fromAdj (fun i => (h i).core.base) (fun r _ w => (ask r w).lo)
      (fun r _ w => (backwards r w).first),
    .fromAdj (fun i => (h i).core.high) (fun r _ w => (ask r w).hi)
      (fun r _ w => (backwards r w).last),
    .fromAdj (fun i => (h i).residual) (fun r _ w => (ask r w).mark) ?_⟩
  intro J E e r z w
  have q := v.atCtx r
  have new := q.bounded (n:=fun _ => 1) (fun _ => Nat.le_refl _)
  have l (i : J) := (v.ok (e i)).link 1 (Nat.le_refl _) (Nat.le_refl _)
  simp only [fun i => (v.ok i).unit] at l
  have m := (u.atCtx r).right.right
  unfold Window.moves sheet at m
  have a := readFloor q.perm (fun i => (new.ok i).residual.adjoint (q.perm.pos i))
    (new.markSize q.perm) m.right.right.right w w
  apply a.eq
  intro i
  have t := (l i).extra.reverse (q.perm.pos i) (new.ok i).residual (Circle.id _) (l i).valid.2 (z i)
  have j : adj (P (e i)) (fun x => x) (z i) = z i := adjIdentity (q.perm.pos i) _
  simpa only [Triple.unit,j] using t

def Nav.seedCanopy (v : Nav 0 D c) (b : Bool)
    (a : Fast 0 D (fun i => seedlings ((c i).kid b))) (h : ∀ i, 0<(c i).h) :
    Canopy 0 D (fun i => (c i).kid b) (fun _ => Agenda.initial)
      (fun i => Orchard.plant ((c i).kid b)) :=
  ⟨fun i => complete ((v.ok i).child (h i) b),v.per,
    v.small.mono (fun _ => Nat.sub_le ..),Poly.const D 1,a⟩

def Nav.branch (v : Nav 0 D c) (h : ∀ i, (c i).jobs≠[]) (u : ∀ i, 0<(c i).h)
    (r : Fast 0 D (fun i => pair (seedlings ((c i).kid false)) (seedlings ((c i).kid true)))) :
    Work 2 D (fun i => firstCost (c i)) (fun i => seedlings (c i)) := by
  have y (i : I) := plant_node (u i)
  have x := (v.seedCanopy false r.left u).column
  have z := (v.seedCanopy true r.right u).column
  have f := (x.fetch) (Access.refl D) (j:=fun _ => 1) (Word.int D 1) (fun _ => Nat.le_refl _)
  have g := (z.fetch) (Access.refl D) (j:=fun _ => 1) (Word.int D 1) (fun _ => Nat.le_refl _)
  apply Fast.freeze ((f.both g).raiseTo 2)
  intro E e data
  apply (v.atCtx e).assemble h
  · simp only [y,rootNode,left]
    exact (x.atCtx e).initialView data.left
  · simp only [y,rootNode,right]
    exact (z.atCtx e).initialView data.right
  simp only [y,rootNode,rest]
  exact r.atCtx e

def Nav.empty (_v : Nav 0 D c) (h : ∀ i, (c i).jobs=[]) :
    Fast 0 D (fun i => seedlings (c i)) := by
  apply (Fast.nil D).eq
  intro i
  unfold seedlings
  symm
  apply Orchard.unused
  rw [plant_head,seed,ite_eq_left (h i),show Deck.empty.width = fun _ => 0 from rfl,
    Agenda.used_zero]

end Two.Machine
