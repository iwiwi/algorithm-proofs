module
public import Reach.NamedRoots

@[expose] public section

/-! Transfer a binary tree to a live piece. A nontrivial join
must land on an actual local edge. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch
variable {V E Y J F : Type} [DecidableEq V] [DecidableEq Y]
  {p : Ends V E} {q : Ends Y J} {ι : Y → V} {η : J → E}
  {s : State F E} {L : List E} {U : List V} {B C : V → VertexTree V}
  {N : V → Nat} {a : Signal V} {u : Point Y J → Nat} {v : VertexTree V}
  {n w : Nat} {x : V} {y : Y}

def contains (a : Signal V) (ι : Y → V) := ∀ x, a x = true → ∃ y, ι y = x

omit [DecidableEq V] [DecidableEq Y] in
theorem same_tags (z : contains a ι) (g : ∀ y, u (.inl y) = N (ι y)) :
    tags u (a ∘ ι) = tags (fake N) a := by
  funext l
  apply Bool.eq_iff_iff.mpr
  rw [tag_on,tag_on]
  constructor
  · rintro ⟨y,h,t⟩
    exact ⟨ι y,(g y).symm.trans h,t⟩
  rintro ⟨x,h,t⟩
  obtain ⟨y,rfl⟩ := z _ t
  exact ⟨_,(g y).trans h,t⟩

omit [DecidableEq V] [DecidableEq Y] in
theorem cut_back (d : Piece p s q ι η) (b : sparse p s.tree a) :
    sparse q (localTree s η) (a ∘ ι) := by
  apply Patch.pull d.labels b
  intro e g
  exact ⟨g.1,(d.crossed _ _ _ (fun _ => rfl)).mpr g.2⟩

omit [DecidableEq V] [DecidableEq Y] in
theorem split_back {c : Bool → Signal V} (d : Piece p s q ι η) (b : Division p a c)
    (z : contains a ι) {e : E} (m : s.tree e)
    (r : c false (p e).1 = true) (l : c true (p e).2 = true) :
    Division q (a ∘ ι) (fun i => c i ∘ ι) := by
  refine ⟨fun v => b.either (ι v),fun _ _ _ => b.disjoint _ _ _,?_⟩
  obtain ⟨y,w⟩ := z _ (b.subset _ _ r)
  obtain ⟨j,rfl⟩ := d.closed _ m _ (.inl w)
  rw [d.ends] at r l
  exact ⟨j,(q j).1,(q j).2,.inl rfl,r,l⟩

def localizes (v : VertexTree V) (p' : Ends Y J) (t : PredV J)
    (ι : Y → V) (u : Point Y J → Nat) (N : V → Nat) :=
  ∃ t' : VertexTree Y, t'.set = v.set ∘ ι ∧ t'.valid p' t ∧ t'.height = v.height ∧
    t'.display u = render N v

theorem to_piece (d : Piece p s q ι η) (b : s.tree = member L)
    (g : ∀ y, u (.inl y) = N (ι y)) (m : v.valid p (member L)) (r : genuine p L v)
    (z : contains v.set ι) : localizes v q (localTree s η) ι u N := by
  induction v with
  | leaf x =>
    obtain ⟨y,e⟩ := z x (by simp [VertexTree.set,unit])
    subst x
    have eq : unit y = unit (ι y) ∘ ι := by
      funext w
      apply Bool.eq_iff_iff.mpr
      simp only [unit,Function.comp_apply,decide_eq_true_eq]
      exact ⟨congrArg ι,fun h => d.vertices h⟩
    refine ⟨.leaf y,eq,True.intro,rfl,?_⟩
    rw [VertexTree.set] at z
    rw [VertexTree.display,render,VertexTree.display,eq,same_tags z g]
  | fork a c ih =>
    rw [VertexTree.valid] at m
    rw [genuine] at r
    have children (i) := ih i (m.2.2 i) (r.2 i) (fun x h => z _ (m.1.subset _ _ h))
    let k := fun i => (children i).choose
    have t (i) : (k i).set = (c i).set ∘ ι ∧ (k i).valid q (localTree s η) ∧
        (k i).height = (c i).height ∧ (k i).display u = render N (c i) :=
      (children i).choose_spec
    refine ⟨.fork (a ∘ ι) k,rfl,?_,?_,?_⟩
    · rw [VertexTree.valid,show (fun i => (k i).set) = (fun i => (c i).set ∘ ι) from
        funext (fun i => (t i).1)]
      obtain ⟨e,l,q',u'⟩ := r.1
      exact ⟨split_back d m.1 z (b.symm ▸ l) q' u',cut_back d (b.symm ▸ m.2.1),
        fun i => (t i).2.1⟩
    · rw [VertexTree.height,VertexTree.height,(t false).2.2.1,(t true).2.2.1]
    rw [VertexTree.set] at z
    rw [VertexTree.display,render,VertexTree.display,same_tags z g]
    exact congrArg _ (funext (fun i => (t i).2.2.2))

end Reach.Pairs
