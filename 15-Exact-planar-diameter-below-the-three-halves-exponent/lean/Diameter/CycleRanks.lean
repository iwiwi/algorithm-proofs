module

public import Diameter.BandMap

@[expose] public section

/-!
# Local and concatenated ranks on permutations
-/

namespace Diameter.CycleRanks

open Planar.QCircuit Planar.QFace Cycles

variable {D F : Type} {h f k : Nat} {a : D → F} {s : D → D} {r : D → Nat}
  {I : Index D h} {J : Index F f} {c d e : D}

def Ranks (s : D → D) (a : D → F) (r : D → Nat) :=
  ∀ x, ∃ g, a g = x ∧ ∀ d, a d = x → r d = offset s g d

theorem short (I : Index D h) (o : Orbits s a) (p : a c = a d) :
    offset s c d < I.count (fun y => a y = a d) := by
  let i := offset s c d
  let z := (o.iff ..).mp p
  let f (x : Fin (i+1)) := visit s c x.val
  have eq (x y) (h : f x = f y) : x = y := by
    have b : x.val ≤ offset s c d := Nat.le_of_lt_succ x.isLt
    have e : y.val ≤ offset s c d := Nat.le_of_lt_succ y.isLt
    exact Fin.ext (by rw [←offset_fixed z b,←offset_fixed z e,show visit s c x.val = _ from h])
  have lim := (Index.fin (i+1)).image_bound I (P:=fun _ => True)
    (Q:=fun y => a y = a d) f
    (fun x _ => ((o.iff ..).mpr (follows s c x.val)).symm.trans p) eq
  rw [Index.everything] at lim
  exact lim

theorem small (I : Index D h) (o : Orbits s a) (q : Ranks s a r) (d : D) :
    r d < I.count (fun y => a y = a d) := by
  obtain ⟨x,p,u⟩ := q (a d)
  rw [u d rfl]
  exact short I o p

theorem one (o : Orbits s a) (q : Ranks s a r) (p : a d = a e) (eq : r d = r e) :
    d = e := by
  obtain ⟨x,t,u⟩ := q (a e)
  rw [u d p,u e rfl] at eq
  exact offset_inj ((o.iff ..).mp (t.trans p.symm)) ((o.iff ..).mp t) eq

def roll (n i : Nat) := if i+1 < n then i+1 else 0

theorem step (I : Index D h) (o : Orbits s a) (q : Ranks s a r) (d : D) :
    r (s d) = roll (I.count (fun y => a y = a d)) (r d) := by
  obtain ⟨x,p,u⟩ := q (a d)
  rw [u d rfl,u _ (o.fixed _)]
  by_cases last : s d = x
  · rw [last,offset_start,roll]
    have le : I.count (fun y => a y = a d) ≤ offset s x d+1 := by
      let xs := (List.range (offset s x d+1)).map (visit s x)
      suffices a : I.count (fun y => a y = a d) ≤ xs.length by simpa [xs] using a
      apply I.cover
      intro y hy
      apply List.mem_map.mpr
      have hit := (o.iff ..).mp (p.trans hy.symm)
      have b := none_after o p rfl last y
      have l : offset s x y < offset s x d+1 :=
        Nat.lt_of_not_ge fun ge => b ⟨p.trans hy.symm,ge⟩
      exact ⟨_,List.mem_range.mpr l,(offset_ok hit).1⟩
    rw [ite_eq_right (Nat.not_lt.mpr le)]
  have adv := offset_next I o p last
  have le := short I o (p.trans (o.fixed _).symm)
  rw [o.fixed,adv] at le
  rw [roll,ite_eq_left le,adv]

end Diameter.CycleRanks
