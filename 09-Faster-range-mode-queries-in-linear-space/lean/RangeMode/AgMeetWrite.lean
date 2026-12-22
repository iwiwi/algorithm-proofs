module

public import RangeMode.AgMeetStart

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet Thin

theorem Ends.append {n m : Nat} {v w : Mem} (h : Ends n w) :
    Ends (m+n) (Thin.append m v w) := by
  intro i hi; rw [Thin.append, ite_eq_right (by omega)]
  apply h; omega

def extendedSize (p : Meet.Shape) (l : Items) (s : Nat) :=
  p.layers + ((p.shape p.depth).cells + (p.P + startSize p l s))

theorem meet_end (p : Meet.Shape) (l : Items) (s : Nat) :
    Ends (extendedSize p l s) (p.write l s) :=
  (stream_end (p.n 0) (p.first l s)).append.append.append

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Meet.Shape}
  {l : I → Items} {s : I → Nat}

theorem LocalShape.wordsZ (h : LocalShape e a p) (i : I) :
    (p i).words ≤ (a i).Z^17 := by rw [←h.zeq]; exact (p i).words_le

theorem LocalShape.extended (h : LocalShape e a p) (i : I) (l : Items) (s : Nat) :
    extendedSize (p i) l s≤(a i).Z^18 := by
  have hw := h.wordsZ i
  have ht := start_limit (p i) l s
  rw [h.zeq] at ht
  have := Nat.le_trans (oneZ (a i)) ((a i).power (show 1≤17 by decide))
  have := factorZ (a i) (k:=17) (Nat.le_refl _)
  unfold Meet.Shape.words at hw
  unfold extendedSize; simp only [Nat.reduceAdd] at *; omega

theorem Seeded.full (h : Seeded e a p s) (u : ItemData e a l) :
    Writes e (fun i => extendedSize (p i) (l i) (s i))
      (fun i => (p i).write (l i) (s i)) (fun i => (a i).Z^28) (fun i => 8*(a i).Z) := by
  refine (h.layers u).join ((((h.codec h.stats.depth (fun _ => Nat.le_refl _)).table _).mono
    ?_).join ((h.keys u).join (h.start u)))
  intro i
  have hw := h.wordsZ i
  unfold Meet.Shape.words at hw
  exact Nat.le_trans (Zpower_le _ (k:=3) (j:=17) (by dsimp only; omega) (Nat.le_refl _))
    ((a i).power (by decide))

theorem Seeded.write (h : Seeded e a p s) (u : ItemData e a l) :
    Writes e (fun i => (a i).Z^17) (fun i => (p i).write (l i) (s i))
      (fun i => (a i).Z^28) (fun i => (a i).Z^19) := by
  refine (h.full u).window h.room (h.Zpow 17 (by decide)) (fun _ => meet_end _ _ _) ?_ ?_
    (fun i => Nat.le_trans (h.extended i _ _) ((a i).power (by decide)))
    (fun i => (a i).power (by decide))
  · intro i
    have := factorZ (a i) (k:=18) (Nat.le_refl _)
    have := Nat.le_trans (factorZ _ (oneZ (a i))) ((a i).power (show 2≤18 by decide))
    have := h.extended i (l i) (s i)
    simp only [Nat.reduceAdd] at *; omega
  intro i; have := factorZ (a i) (h.extended i (l i) (s i)); simp only [Nat.reduceAdd] at *; omega

end RangeMode.AG
