module
public import Reach.FirmRoot

@[expose] public section

/-! A link within one block. The exposed nodes and the surviving sides are determined by endpoint incidence. -/
namespace Reach.Sep
open Wagner
variable {V E : Type} {p : E → PredV V} {J A B C D : PredV E} {x y : V} {e : E} {k : Nat}

variable {K : PredV E} {L : PredV (PredV E)}

structure Link (p : E → PredV V) (J K : PredV E) (e : E) : Prop extends Added J K e where
  block : joined p J 2
  next : joined p K 2
  pair : bounded p K 2
  live : filled J
  many : ¬solo J

def houses (p : E → PredV V) (e : E) (A : PredV E) := p e ⊑ touch p A
def exposed (p : E → PredV V) (e : E) (L : PredV (PredV E)) := ∀ A, L A → ¬houses p e A

def survives (p : E → PredV V) (J : PredV E) (e : E) (A : PredV E) :=
  houses p e (J ⊟ A)

theorem houses.grow (h : houses p e A) (l : A ⊑ B) : houses p e B :=
  sub.trans h (touch_sub l)

theorem survives.sub (h : survives p J e B) (l : A ⊑ B) : survives p J e A :=
  houses.grow h (between l)

variable [Listed V] [Listed E] (d : Link p J K e)
include d

omit [Listed V] [Listed E] in
theorem Link.old_bound : bounded p J 2 := fun _ t => d.pair _ (d.prev _ t)

omit [Listed E] in
theorem Link.live_ends : houses p e J := by
  have l := d.toAdded.marker_rim d.next d.pair d.live
  intro x h
  rw [←l] at h
  exact (show K ⊟ atom e = J from d.toAdded.drop) ▸ h.2

omit [Listed E] in
theorem Link.size_pair : size (p e) = 2 :=
  atom_mass d.next d.pair d.here (d.toAdded.drop.symm ▸ d.live)

omit [Listed E] in
theorem Link.test (u : Tight p J 2 A) : Tight p K 2 A ↔ survives p J e A := by
  rw [d.toAdded.retains d.block u]
  constructor
  · intro h x m
    apply Classical.byContradiction; intro n
    exact h _ ⟨(split_touch u.le (d.live_ends x m)).resolve_right n,n⟩ m
  exact fun v _ w t => w.2 (v _ t)

theorem Link.top : Node p K 2 (topNode p J K) := d.toAdded.node d.pair d.live d.many
omit [Listed E] in
theorem Link.pole (h : parallel (rim p K) (topNode p J K)) (a : Child p K 2 J A) :
    rim p J A = p e := by
  have b : topNode p J K A := .inr a
  exact ((d.toAdded.frame d.block d.next a.below a.solid.1).same.trans
    (h _ _ b (d.toAdded.marker p))).trans (d.toAdded.marker_rim d.next d.pair d.live)

end Reach.Sep
