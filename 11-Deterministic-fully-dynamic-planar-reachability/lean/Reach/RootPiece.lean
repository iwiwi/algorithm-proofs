module
public import Reach.NewBundles

@[expose] public section

/-! The skeleton at a newly inserted link in a block cannot be serial. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

theorem Node.room_each {L : PredV (PredV E)} (q : Node p J k L) :
    plenty L := by
  intro A v
  obtain ⟨e,t,r⟩ := (q.closed _ v).1.outside
  obtain ⟨B,l,m⟩ := q.cover _ t
  exact ⟨B,l,fun h => r ((show B=A from h) ▸ m)⟩

theorem not_two [Listed E] {a b c} (u : A a) (v : A b) (w : A c) (n : a ≠ b)
    (l : c ≠ a) (r : c ≠ b) : size A ≠ 2 := by
  intro h
  have e := (two_sub u v).equal (by rw [h,double_size n]; exact Nat.le_refl _)
  rw [←e] at w
  exact w.elim l r

variable {K : PredV E} [Listed E] [Listed V]
variable (g : Added J K e) (r : joined p J 2) (s : joined p K 2) (t : bounded p K 2)
variable (j : filled J) (w : ¬solo J)

include g
omit [Listed E] [Listed V] in
theorem Added.extra : K ⊟ J = atom e :=
  sub.anti (fun _ h => (g.only _ h.1).resolve_left h.2) (atom_sub ⟨g.here,g.fresh⟩)

def topNode (p : E → PredV V) (J K : PredV E) := hub p K 2 J

omit [Listed E] [Listed V] in
theorem Added.marker (p : E → PredV V) : topNode p J K (atom e) :=
  Or.inl g.extra.symm

include t j
omit [Listed E] in
theorem Added.rootSide : strongSide p K 2 J := by
  have q := (single_strong t g.here (show filled (away K e) from g.drop.symm ▸ j)).rev
  rw [show K ⊟ atom e = J from g.drop] at q
  exact q

omit [Listed E] in
include s in
theorem Added.marker_rim : rim p K (atom e) = p e :=
  atom_border s t g.here (g.drop.symm ▸ j)

include w
theorem Added.node : Node p K 2 (topNode p J K) := hub_node (g.rootSide t j) t w

include r s
theorem Added.alternatives (x) (u : p e x) :
    ∃ A B, Child p K 2 J A ∧ Child p K 2 J B ∧ A ≠ B ∧ rim p K A x ∧ rim p K B x := by
  have q := g.node t j w
  have l := g.marker p
  have v : rim p K (atom e) x := by rwa [g.marker_rim s t j]
  obtain ⟨A,a,b,n⟩ := another (q.joined s) q.ceiling q.room_each l v
  have c := q.to_child l a n
  rw [show K ⊟ atom e = J from g.drop] at c
  have d := g.frame r s c.below c.solid.1
  have z : rim p J A x := d.same.symm ▸ b
  obtain ⟨f,⟨m,o⟩,y⟩ := z.2
  obtain ⟨B,h,i⟩ := child_at (g.rootSide t j) t w m
  exact ⟨A,B,c,h,fun e' => o (e'.symm ▸ i),b,⟨f,i,y⟩,e,⟨g.here,fun d =>
    g.fresh (h.inside _ d)⟩,u⟩

theorem Added.not_serial : ¬serial (rim p K) (topNode p J K) := by
  obtain ⟨x,u⟩ := nonzero (A:=p e) (by
    rw [atom_mass s t g.here (show filled (away K e) from g.drop.symm ▸ j)]
    decide)
  obtain ⟨A,B,a,b,n,i,l⟩ := g.alternatives r s t j w x u
  have v : rim p K (atom e) x := by rwa [g.marker_rim s t j]
  intro z
  have f := z x ⟨_,g.marker p,v⟩
  refine not_two (A:=localEdges (rim p K) (topNode p J K) x)
    (a:=A) (b:=B) (c:=atom e) ⟨.inr a,i⟩ ⟨.inr b,l⟩ ⟨g.marker p,v⟩ n ?_ ?_ f
  · exact fun h => g.fresh (a.inside e (by rw [←h]; exact rfl))
  exact fun h => g.fresh (b.inside e (by rw [←h]; exact rfl))

end Reach.Sep
