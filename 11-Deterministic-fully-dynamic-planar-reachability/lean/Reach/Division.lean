module
public import Reach.Fabric

@[expose] public section

/-! Vertex partitions of the original rotation. A witness for
a binary join is a single physical edge between its parts. -/
namespace Reach.Tape
open Flux Words Boundary
variable {V F E : Type} {p : Ends V E} {a : Signal V} {c : Bool → Signal V}
    {L : List E} {j : V → Nat}

structure Division (p : Ends V E) (a : Signal V) (c : Bool → Signal V) : Prop where
  either : ∀ v, a v = true ↔ ∃ i, c i v = true
  disjoint : ∀ i k v, c i v = true → c k v = true → i = k
  across : ∃ e x y, joins p e x y ∧ c false x = true ∧ c true y = true

namespace Division
variable (h : Division p a c)
include h

theorem subset (i : Bool) (x : V) (v : c i x = true) : a x = true := (h.either x).mpr ⟨i,v⟩

theorem inhabited : ∃ x, a x = true := by
  obtain ⟨_,x,_,_,v,_⟩ := h.across
  exact ⟨x,h.subset _ _ v⟩

theorem together (all : ∀ e, e ∈ L) (q : ∀ i, induced p L (c i)) : induced p L a := by
  let H := whole p (L.filter (internal p a))
  have lift (i x y) (l : c i x = true) (r : c i y = true) : Path H x y := by
    apply (q i _ _ l r).expand
    rintro _ _ ⟨e,m,j'⟩
    obtain ⟨t,u⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2
    exact .edge ⟨e,List.mem_filter.mpr ⟨all e,
      Bool.and_eq_true_iff.mpr ⟨h.subset _ _ t,h.subset _ _ u⟩⟩,j'⟩
  obtain ⟨e,x,y,z,l,r⟩ := h.across
  have ok : internal p a e = true := by
    unfold internal
    rcases z with v|v <;> simp [v,h.subset _ _ l,h.subset _ _ r]
  have link : Path H x y := .edge ⟨e,List.mem_filter.mpr ⟨all e,ok⟩,z⟩
  have vroot (w : V) (act : a w = true) : Path H x w := by
    obtain ⟨i,t⟩ := (h.either w).mp act
    cases i
    · exact lift _ _ _ l t
    · exact link.trans (lift _ _ _ r t)
  exact fun _ _ m n => (reverse (vroot _ m)).trans (vroot _ n)

variable [DecidableEq F] {d : Ends F E} {r : Dart E → Dart E}
    {R : Panel (relabel p j) d r L} {C : Bool → Panel (relabel p j) d r L}

theorem unite (up : Encodes (p := p) a j R)
    (down : ∀ i, Encodes (p := p) (c i) j (C i)) : Union R C := by
  constructor
  · intro x
    constructor
    · intro jx
      obtain ⟨y,rfl⟩ := up.back x jx
      rw [Panel.openSet,up.tag,h.either] at jx
      obtain ⟨i,t⟩ := jx
      exact ⟨i,((down i).tag y).trans t⟩
    · rintro ⟨i,u⟩
      obtain ⟨y,rfl⟩ := (down i).back x u
      exact (up.tag _).trans (h.subset _ _ (((down i).tag y).symm.trans u))
  · intro i k x l m
    obtain ⟨y,rfl⟩ := (down i).back x l
    exact h.disjoint _ _ y (((down i).tag y).symm.trans l) (((down k).tag y).symm.trans m)
  · obtain ⟨e,x,y,z,l,r'⟩ := h.across
    refine ⟨e,?_,?_⟩
    · rw [up.keep]
      rcases z with v|v <;> simp [internal,v,h.subset _ _ l,h.subset _ _ r']
    · cases w : oldSet C e
      · rfl
      obtain ⟨i,m⟩ := (old_hit C e).mp w
      rw [(down i).keep] at m
      have b : c i x = true ∧ c i y = true := by
        rcases z with v|v <;> simpa [internal,v,and_comm] using m
      exact False.elim (Bool.false_ne_true
        ((h.disjoint _ _ _ l b.1).trans (h.disjoint _ _ _ b.2 r')))

end Division

theorem gradients_map [DecidableEq E] (f : exactGradients p L) (inj : Inject j) :
    exactGradients (relabel p j) L := by
  intro e k
  obtain ⟨c,w⟩ := f e k
  obtain ⟨b,m,_⟩ := labels_exist inj c
  refine ⟨b,fun x a => ?_⟩
  rw [← w _ a]
  simp [delta,relabel,m]

end Reach.Tape
