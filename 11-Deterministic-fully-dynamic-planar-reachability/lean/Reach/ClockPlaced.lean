module
public import Reach.ClockNear

@[expose] public section

/-! Reversing the interior slots gives the required nesting at a common head. This completes the geometric proof for any correctly scheduled second traversal. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}
variable {B : State} {H : Wave.Arcs}
namespace Second
variable (t : Second A E B H)
include t

variable {side : Back A E → Bool} {k : Rank}

theorem reversed (q : Timed A E B side k) (a : stemOf e x) (b : stemOf f x)
    (h : side e = side f) (p : tip k e < tip k f) : plug k f < plug k e := by
  rw [q.tip_pos,q.tip_pos,Slots.first_lt] at p
  rw [q.enter b,q.enter a,h]
  have := t.stamp f
  unfold insert slot bias
  omega

theorem placed (q : Timed A E B side k) (r : Nat) : Placed A E r k side :=
  ⟨fun {_} _ => t.oriented q _,fun {_ _ _} _ _ a _ h => t.nearby q a h,
    fun {_ _ _} _ _ a b _ u h => t.reversed q a b u h⟩

def Sorted (t : Second A E B H) :=
  ∀ ⦃a b : Branch A E⦄, src a = src b → pre B (target a) < pre B (target b) →
    LR.Le (t.g.layout.weight a) (t.g.layout.weight b)

theorem ranked (q : Timed A E B side k) (d : t.Sorted) (r : Nat) : Ranked t.g r k := by
  intro a b _ u h
  rw [q.begin,q.begin,Slots.first_lt] at h
  exact d u h

theorem clear (p : allowed (plain E)) (q : Timed A E B t.g.layout.signs k)
    (d : t.Sorted) (h : Root A r) : Clears A E r k :=
  (t.contour q h).clear p (t.ranked q d r) (t.placed q r)

theorem planar (p : allowed (plain E)) (q : Timed A E B t.g.layout.signs k)
    (d : t.Sorted) (h : Root A r)
    {π : Pin A E r → Pin A E r} (n : ∀ i, Chords.Next (Pin.num k) i (π i)) :
    let u := t.contour q h
    (Pin.canvas u (Chords.next_inj (Pin.inject u) n)
      (Chords.next_linear (Pin.inject u) n)).s.planar :=
  Pin.finish_map _ _ _ (t.clear p q d h)

end Second

end Reach.DF
