module

public import Convolution.Lists
public import Convolution.Transform.Split

@[expose] public section
set_option autoImplicit false

/-! Work for materializing rectangular tables of signed entries. -/

namespace MSSC
variable {A B C I : Type} [Model A] [Model B] [Model C] {n b t : I → Nat} {x : I → A}
    {xs : I → List B}

def Batch.spread [Sized C] [DecidableEq C] {k : I → B → C} {w : I → B → Int}
    (h : Batch n x xs b) (hb : Small n b)
    (hk : Known (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => k p.1 p.2.val))
    (hw : Known (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => w p.1 p.2.val)) :
    Work n x (fun i => MSSC.scatter ((xs i).map (fun u => (k i u,w i u)))) b := by
  have ht := h.map (f := fun i u => (k i u,w i u)) (hk.pair hw).fast
  exact ht.scatter (ShortRows.image (hk.pair hw).small) (Small.ofWithin ht.count hb)

omit [Model A] in
theorem ShortTable.minus {f g : I → A → Int} (hf : ShortTable n f) (hg : ShortTable n g) :
    ShortTable n (fun i a => f i a - g i a) := Small.isub hf hg

def support [DecidableEq B] (l : List B) (u : B → Int) (z : B) :=
  if z ∈ l then u z else 0

omit [Model B] in
theorem support_off [DecidableEq B] {l : List B} {z : B} (u : B → Int) (h : z ∉ l) :
    support l u z = 0 := ite_eq_right h

omit [Model B] in
theorem support_on [DecidableEq B] {l : List B} {z : B} (u : B → Int) (h : z ∈ l) :
    support l u z = u z := ite_eq_left h

def Batch.support [Sized B] [DecidableEq B] {v : I → B → Int}
    (h : Batch n x xs t) (hs : ShortRows n xs) (ht : Small n t)
    (hn : ∀ i, (xs i).Nodup)
    (hv : Known (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val)) (fun p => v p.1 p.2.val)) :
    Work n x (fun i => MSSC.support (xs i) (v i)) t := by
  apply (h.array hs ht hv).change
  intro i; funext z
  exact tabulate (hn i) (v i) z

omit [Model B] in
theorem ShortTable.wrap [DecidableEq B] {v : I → B → Int}
    (h : ShortTable n v) (xs : I → List B) :
    ShortTable n (fun i => support (xs i) (v i)) := by
  obtain ⟨u,hu,hv⟩ := h.cap
  apply ShortTable.ofBound (Small.pow2 hu)
  intro i z
  unfold support
  split
  · exact hv i z
  · exact Nat.zero_le _

namespace Shifts

abbrev Grid := Nat × Nat → Int

def grid (h m : Nat) := cross (List.range h) (List.range m)

@[simp] theorem mem_grid {h m i j : Nat} :
    (i,j) ∈ grid h m ↔ i<h ∧ j<m := by simp [grid]

theorem unique_grid (h m : Nat) : (grid h m).Nodup :=
  nodup_cross List.nodup_range List.nodup_range

def array (h m : Nat) (f : Nat → Nat → Int) : Grid :=
  support (grid h m) (fun p => f p.1 p.2)

theorem lookup {i j h m : Nat} (f : Nat → Nat → Int) (hi : i<h) (hj : j<m) :
    array h m f (i,j) = f i j := support_on _ (mem_grid.mpr ⟨hi,hj⟩)

theorem array_bound {h m u : Nat} {f : Nat → Nat → Int}
    (hv : ∀ i < h, ∀ j < m, (f i j).natAbs ≤ u) (p : Nat × Nat) :
    (array h m f p).natAbs ≤ u := by
  obtain ⟨i,j⟩ := p
  unfold array support
  split
  · rename_i hm; exact hv _ (mem_grid.mp hm).1 _ (mem_grid.mp hm).2
  · exact Nat.zero_le _

variable {h m : I → Nat}

theorem short_grid (hh : Small n h) (hm : Small n m) :
    ShortRows n (fun i => grid (h i) (m i)) :=
  (ShortRows.range hh).cross (.range hm)

def grid_work (hh : Known n x h) (hm : Known n x m) (ph : ∀ i, 0 < h i) (pm : ∀ i, 0 < m i) :
    Batch n x (fun i => grid (h i) (m i)) (fun i => h i * m i) := by
  have a := (Batch.range hh).grow (.by_le (b := fun i => h i*m i) fun i => Nat.le_mul_of_pos_right _ (pm i))
  have z := (Batch.range hm).grow (.by_le (b := fun i => h i*m i) fun i => Nat.le_mul_of_pos_left _ (ph i))
  exact a.cross z (by simp only [List.length_range]; exact .refl _ _)

abbrev Entry (h m : I → Nat) := AtList (fun i => grid (h i) (m i))

def materialize {f : I → Nat → Nat → Int} (hh : Known n x h) (hm : Known n x m)
    (ph : ∀ i, 0 < h i) (pm : ∀ i, 0 < m i)
    (hw : Known (fun p : Entry h m => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val.1 p.2.val.2)) :
    Work n x (fun i => array (h i) (m i) (f i)) (fun i => h i * m i) :=
  (grid_work hh hm ph pm).support (short_grid hh.small hm.small)
    (hh.small.mul hm.small) (fun _ => unique_grid ..) hw

end Shifts
end MSSC
