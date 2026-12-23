module

public import Diameter.Angles
public import Diameter.Layer

@[expose] public section

/-!
# Numbering a rotation by a scan of its cycles

Each iteration sets one previously unset position in a sparse
dictionary. Fuel is a safety bound only. The work induction charges
the changing count of positions left on this cycle.
-/

namespace Diameter.Cycles

open Planar.QCircuit Planar.QFace Planar.Credit Climb
open scoped Classical

variable {D V : Type} {a : D → V} {f : D → D} {h n k b i : Nat}
  {g d : D} {I : Index D h} {J : Index V n} {K : D → Nat}

noncomputable def Remaining (f : D → D) (a : D → V) (g : D) (i : Nat) (e : D) :=
  a g = a e ∧ i ≤ offset f g e

theorem drop (I : Index D h) (p : a g = a d) (atD : offset f g d = i) :
    I.count (Remaining f a g (i+1)) + 1 ≤ I.count (Remaining f a g i) := by
  have t := I.single d
  apply Nat.le_trans (Nat.le_of_eq (congrArg (fun q => I.count (Remaining f a g (i+1))+q)
    t.symm))
  unfold Index.count Index.mass
  rw [←total_add]
  apply total_le
  intro e _
  by_cases eq : e = d
  · subst e; simp [Remaining,p,atD]
  by_cases ok : a g = a e
  · simp [Remaining,ok,eq]; split <;> split <;> omega
  simp [Remaining,ok,eq]

theorem none_after (o : Orbits f a) (p : a g = a d) (atD : offset f g d = i)
    (endAt : f d = g) (e : D) : ¬Remaining f a g (i+1) e := by
  rintro ⟨same,big⟩
  have h := offset_ne ((o.iff _ _).mp same) (show 0 < i+1 by omega) big
  have step := (offset_ok ((o.iff _ _).mp p)).1
  rw [atD] at step
  exact h (by rw [visit,visit,step,endAt])

variable [DecidableEq D]

def scan (K : D → Nat) (f : D → D) (g : D) :
    Nat → D → Nat → Trie Nat → Meter (Trie Nat)
  | 0, _, _, T => ⟨T,1⟩
  | fuel+1, d, i, T =>
    let u := T.put (K d) i
    if f d = g then u.add 2
    else (scan K f g fuel (f d) (i+1) u.out).add (u.work+3)

def Entry (f : D → D) (a : D → V) (K : D → Nat) (g : D) (i : Nat)
    (T H : Trie Nat) :=
  ∀ e, (H.key (K e)).out =
    if Remaining f a g i e then offset f g e else (T.key (K e)).out

theorem scan_spec (I : Index D h) (o : Orbits f a) (key : Keys K k)
    (p : a g = a d) (atD : offset f g d = i)
    (left : I.count (Remaining f a g i) ≤ b) (T : Trie Nat) :
    let p := scan K f g b d i T
    Entry f a K g i T p.out ∧ p.work ≤ I.count (Remaining f a g i)*(k+4) := by
  induction b generalizing d i T with
  | zero => have := drop I p atD; omega
  | succ b ih =>
    have dec := drop I p atD
    have now := T.put_cost i (key.size d)
    have update (e : D) :
        (if Remaining f a g (i+1) e then offset f g e else ((T.put (K d) i).out.key (K e)).out) =
        if Remaining f a g i e then offset f g e else (T.key (K e)).out := by
      rw [Trie.key_put]
      by_cases eq : e = d
      · subst e; simp [Remaining,p,atD]
      have ne : K e ≠ K d := fun h => eq (key.one _ _ h)
      have iff : Remaining f a g (i+1) e ↔ Remaining f a g i e := by
        constructor
        · exact fun a => ⟨a.1,Nat.le_of_succ_le a.2⟩
        rintro ⟨a,l⟩
        have diff : offset f g e ≠ i :=
          fun h => eq (offset_inj ((o.iff _ _).mp a) ((o.iff _ _).mp p) (h.trans atD.symm))
        exact ⟨a,by omega⟩
      simp only [iff,ne,↓reduceIte]
    have pay := Nat.mul_le_mul_right (k+4) dec
    rw [Nat.succ_mul] at pay
    rw [scan]
    dsimp only
    split
    next eq =>
      refine ⟨fun e => ?_,by rw [Meter.add_work]; omega⟩
      have a := update e
      rwa [ite_eq_right (none_after o p atD eq e)] at a
    next ne =>
      have next := offset_next I o p ne
      rw [atD] at next
      obtain ⟨data,cost⟩ := ih (p.trans (o.fixed d).symm) next (by omega) (T.put (K d) i).out
      exact ⟨fun e => (data e).trans (update e),by rw [Meter.add_work]; omega⟩

end Diameter.Cycles
