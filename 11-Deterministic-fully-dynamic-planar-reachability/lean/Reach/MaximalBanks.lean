module
public import Reach.BlockLink

@[expose] public section

/-! The arms hanging off the exposed route are the maximal surviving strong sides. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

structure Bank (p : E → PredV V) (J : PredV E) (e : E) (A : PredV E) : Prop where
  solid : strongSide p J 2 A
  keep : survives p J e A
  stop : ∀ B, strongSide p J 2 B → survives p J e B → A ⊑ B → B = A

variable {L : PredV (PredV E)}

theorem bank_of_arm (q : Node p J 2 L) (h : exposed p e L) (a : L A) (b : survives p J e A) :
    Bank p J e A := by
  refine ⟨q.closed _ a,b,?_⟩
  intro B u t l
  rcases q.sits _ u with ⟨C,c,m⟩|⟨C,c,m⟩
  · obtain ⟨f,i⟩ := q.each _ a
    have eq := q.unique _ _ _ c a (m _ (l _ i)) i
    exact (show B ⊑ A from eq ▸ m).anti l
  exact (h _ c (houses.grow t m)).elim
variable {K : PredV E}
variable [Listed V] [Listed E] (d : Link p J K e) (z : ¬parallel (rim p K) (topNode p J K))
include d z

theorem Link.single_pole (a : Tight p J 2 A) (b : survives p J e A) :
    ¬ houses p e A := by
  intro l
  have t := (d.test a).mpr b
  apply d.toAdded.no_pole_pair d.block d.next d.pair d.live d.many z (proper_of a.le a.outside) t
  symm
  exact sub.equal (A:=p e) (fun _ h => ⟨l _ h,b _ h⟩) (by rw [d.size_pair]; exact a.low)

theorem Link.preserves (a : strongSide p J 2 A) (b : survives p J e A) :
    strongSide p K 2 A := by
  have h := (d.test a.1).mpr b
  apply Classical.byContradiction; intro n
  have l := proper_of a.1.le a.1.outside
  exact d.toAdded.no_pole_pair d.block d.next d.pair d.live d.many z l h
    (d.toAdded.lost d.block d.next l a h n d.pair)

theorem Link.no_direct (a : Tight p J 2 A) (b : survives p J e A) :
    ¬solo (J ⊟ A) := by
  rintro ⟨f,h⟩
  have g := a.outside
  rw [h] at g
  have c : J f := (show (J ⊟ A) f from h.symm ▸ (show atom f f from rfl)).1
  have i : touch p (J ⊟ A) = p f := by rw [h,touch_atom]
  apply d.single_pole z a b
  intro x m
  have y := b x m
  rw [i] at y
  have w := (atom_border d.block d.old_bound c (show filled (away J f) from by
    rw [away,←h,back a.le]; exact a.inside))
  rw [←h,rim_rev a.le] at w
  exact (w.symm ▸ y : rim p J A x).1

theorem Link.home (b : Bank p J e A) :
    ∃ L, Node p J 2 L ∧ exposed p e L ∧ L A := by
  have q := hub_node b.solid.rev d.old_bound (d.no_direct z b.solid.1 b.keep)
  have a : hub p J 2 (J ⊟ A) A := .inl (back b.solid.1.le).symm
  refine ⟨_,q,?_,a⟩
  intro B l t
  by_cases h : A=B
  · exact d.single_pole z b.solid.1 b.keep (h.symm ▸ t)
  have u : survives p J e (J ⊟ B) := by rw [survives,back (q.le _ l)]; exact t
  exact (q.third B A l a) (b.stop _ (q.closed _ l).rev u (q.opposite l a h)).symm

end Reach.Sep
