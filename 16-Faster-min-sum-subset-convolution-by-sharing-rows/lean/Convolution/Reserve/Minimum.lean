module

public import Convolution.Reserve.Pass

@[expose] public section
set_option autoImplicit false

namespace MSSC

theorem Passes.evaluates {p : Schedule} {n b j t s : Nat} {f g h y : List Int}
    (r : Passes p n b f g j h y t s) :
    ∀ fuel ≥ t, repeatPass p fuel n b f g j h = some y := by
  induction r with
  | done => intros; rfl
  | step _ _ _ _ _ ht _ ih =>
    intro fuel hf
    rw [repeatPass,ht.evaluates (by omega)]
    simp [decode_array]
    exact ih fuel (by omega)

theorem Passes.unique {p : Schedule} {n b j t s u v : Nat} {f g h y z : List Int}
    (a : Passes p n b f g j h y t s) (c : Passes p n b f g j h z u v) : y=z :=
  Option.some.inj ((a.evaluates (t+u) (by omega)).symm.trans
    (c.evaluates (t+u) (by omega)))

namespace Reserve

open Halves

def merge (x : Input) : Nat → List Int → List Int
  | 0, h => h
  | j+1, h => merge x j (h.zipWith min (output x j))

def result (x : Input) := merge x (passes x.n) (ceilingArray x.n x.b)

theorem ceiling (n b : Nat) : BlockFits n (b+1) (ceilingArray n b) := by
  refine ⟨List.length_replicate,?_⟩
  intro v hv
  have e := (List.mem_replicate.mp hv).2
  rw [e]
  change 2^(b+1)-1 < 2^(b+1)
  have : 0 < 2^(b+1) := Nat.pow_pos (by decide)
  omega

theorem merge_fits (x : Input) (j : Nat) {h : List Int} (hh : BlockFits x.n (x.b+1) h) :
    BlockFits x.n (x.b+1) (merge x j h) := by
  induction j generalizing h with
  | zero => exact hh
  | succ j ih => exact ih (hh.minima (fitsOut x j))

theorem sandwich (x : Input) {s : Mask} (hs : s.length = x.n) (j : Nat) {h : List Int}
    (hh : BlockFits x.n (x.b+1) h) (he : x.solve s ≤ atMask h s) :
    x.solve s ≤ atMask (merge x j h) s ∧ atMask (merge x j h) s ≤ atMask h s ∧
    ∀ i < j, atMask (merge x j h) s ≤ atMask (output x i) s := by
  induction j generalizing h with
  | zero =>
    exact ⟨he,Int.le_refl _,fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ j ih =>
    have e := paired hh.1 (fitsOut x j).1 hs
    obtain ⟨g,k,l⟩ := ih (hh.minima (fitsOut x j)) (by
      rw [e];exact Int.le_min.mpr ⟨he,below x hs j⟩)
    rw [e] at k
    refine ⟨g,Int.le_trans k (Int.min_le_left ..),?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
    · exact l i h'
    · exact Int.le_trans k (Int.min_le_right ..)

theorem correct (x : Input) : Convolution x.n (F x) (G x) (result x) := by
  apply of_optimal (merge_fits x _ (ceiling _ _)).1
  intro s hs
  have h : x.solve s ≤ atMask (ceilingArray x.n x.b) s := by
    have hu := (x.correct.lists.fits (fitsF x) (fitsG x)).atIndex (index s)
    rw [get_encode _ hs] at hu
    have hi := index_lt s
    rw [hs] at hi
    simp only [atMask,ceilingArray,List.getD_eq_getElem?_getD,List.getElem?_replicate,
      hi,↓reduceIte,Option.getD_some]
    change x.solve s ≤ ((2^(x.b+1)-1 : Nat) : Int)
    omega
  obtain ⟨hl,_,hr⟩ := sandwich x hs (passes x.n) (ceiling _ _) h
  obtain ⟨j,hj,he⟩ := reaches x hs
  have hm : atMask (result x) s = x.solve s :=
    Int.le_antisymm (Int.le_trans (hr j hj) (Int.le_of_eq he)) hl
  have ho := at_length x.correct.lists hs
  unfold optimal at ho ⊢
  unfold result at hm
  rw [hm]
  rw [show atMask (encode x.n x.solve) s=x.solve s from get_encode _ hs] at ho
  exact ho

end Reserve
end MSSC
