module
public import Reach.Even

@[expose] public section

/-! Preserve all exterior pairs. Every maximal completion in the
new forest chooses exactly these pairs on wholly exterior edges. -/
namespace Reach.Pairs
open Flux Decrement
variable {V E : Type} {p : Ends V E} {t m n : PredV E} {d : V → Nat}
    {U : List V} {L : List E} {x y z : V} {e f : E}

open Thirds Tape Boundary Centre
variable [DecidableEq V] {B C D : V → VertexTree V} {a b : Signal V}
  {i j k : Nat}
variable {K M : List E} {R S T : PredV V} {b₀ : Bool} {u v w : V} {g : E}

def holds (p : Ends V E) (R : PredV V) (m n : PredV E) :=
  ∀ f, outside p R f → (m f ↔ n f)

namespace Compare
variable (h : Compare p K e R L M B C k) (nd : L.Nodup) (nd' : M.Nodup)
include h

theorem meetAt (o : outside p R f) (z : ¬R x)
    (g : meets (qends p B) f (rep B x)) : meets (qends p C) f (rep C x) := by
  rw [meets,← h.same_ends o,rep,← h.agree x z]
  exact g

include nd nd'

theorem retained (a : selection p L B m) :
    selection p M C (fun f => outside p R f ∧ m f) := by
  constructor
  · exact fun _ u => h.offers nd nd' u.1 (a.good _ u.2)
  intro x f g l y t v
  rw [meets,← h.same_ends l.1] at t
  rw [meets,← h.same_ends y.1] at v
  exact a.apart _ _ _ l.2 y.2 t v

theorem extend (a : full p L B m) (lock : even p R m) :
    ∃ n, full p M C n ∧ holds p R m n := by
  obtain ⟨n,b,z⟩ := choose (h.retained nd nd' a.toMatching)
    (L:=live p M C) (fun _ q => q)
  refine ⟨_,b,?_⟩
  intro f o
  refine ⟨fun q => z f ⟨o,q⟩,?_⟩
  intro w
  have old := h.symm.offers nd' nd o (b.good f w)
  have pay (x) (u : ¬R x) (t : meets (qends p C) f (rep C x))
      (g : covered (qends p B) m (rep B x)) : m f := by
    obtain ⟨l,r,d⟩ := g
    have v := exterior h.old.parts h.old.closed lock r d u
    exact (b.apart _ _ _ (z l ⟨v,r⟩) w (h.meetAt v u d) t) ▸ r
  rcases a.maximal _ old with l|r
  · exact pay _ o.1 (.inl rfl) l
  exact pay _ o.2 (.inr rfl) r

omit nd nd' in
theorem next (a : selection p L B m) (b : selection p M C n)
    (u : even p R m) (v : even p R n) (y : holds p R m n) :
    Compare p K e R L M (contract p B m) (contract p C n) (k+1) := by
  refine ⟨h.region,⟨h.old.ver,made h.old.parts a,close_parent h.old.parts h.old.closed a u⟩,
    ⟨h.new.ver,made h.new.parts b,close_parent h.new.parts h.new.closed b v⟩,?_⟩
  intro x out
  rcases choices a x with ⟨r,d⟩|⟨f,q,g,d⟩
  · have quiet : ¬hits p C n x := by
      rintro ⟨f,q,g⟩
      have o := exterior h.new.parts h.new.closed v q g out
      exact r ⟨_,(y f o).mpr q,h.symm.meetAt o out g⟩
    rw [d,alone quiet,h.agree x out]
  have o := exterior h.old.parts h.old.closed u q g out
  rw [d,joined b ((y f o).mp q) (h.meetAt o out g)]
  unfold fused pair sideBySide cell
  rw [h.agree _ o.1,h.agree _ o.2]

end Compare
end Reach.Pairs
