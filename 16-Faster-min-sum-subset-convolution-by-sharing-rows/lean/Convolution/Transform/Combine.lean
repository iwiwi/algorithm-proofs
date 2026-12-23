module

public import Convolution.Transform.Transform

@[expose] public section
set_option autoImplicit false

/-! Link the three rectangular tables in a cyclic product and discharge
the range conditions for reading all of their entries. -/

namespace MSSC.Shifts

def line (v : Grid) (k t : Nat) := v (k,t)

def padded (h l : Nat) (f : Nat → Int) := array h (2*(2*l)) (block l f)

def spectrum (h l s : Nat) (f : Nat → Int) :=
  applyRows h (2*(2*l)) s (padded h l f)

def frequency (h l s : Nat) (f g : Nat → Int) (k : Nat) :=
  cyclic (2*(2*l)) (line (spectrum h l s f) k) (line (spectrum h l s g) k)

def rebuild (h l s : Nat) (f g : Nat → Int) :=
  applyRows h (2*(2*l)) s (array h (2*(2*l)) (frequency h l s f g))

def decode (h l : Nat) (v : Grid) := foldBlocks h l (read h l (line v))

theorem transform_congr {h m s k z : Nat} {f g : Nat → Nat → Int}
    (hm : 0 < m) (e : ∀ i < h, ∀ t < m, f i t = g i t) :
    transform h m s f k z = transform h m s g k z := by
  apply total_congr
  intro i hi
  exact e i (List.mem_range.mp hi) _ (Nat.mod_lt _ hm)

theorem spectrum_at {h l k t : Nat} (s : Nat) (f : Nat → Int)
    (hk : k < h) (ht : t < 2*(2*l)) :
    line (spectrum h l s f) k t = transform h (2*(2*l)) s (block l f) k t := by
  unfold line spectrum
  rw [applyRows_at hk ht]
  exact transform_congr (by omega) fun _ hi _ hj => lookup _ hi hj

theorem frequency_eq {h l k : Nat} (s : Nat) (f g : Nat → Int) (hk : k < h) :
    frequency h l s f g k = rowsProduct h (2*(2*l)) s (block l f) (block l g) k := by
  funext z
  apply total_congr
  intro t ht
  apply total_congr
  intro u hu
  rw [spectrum_at s f hk (List.mem_range.mp ht),spectrum_at s g hk (List.mem_range.mp hu)]

theorem rebuild_at {h l k t : Nat} (s : Nat) (f g : Nat → Int)
    (hk : k < h) (ht : t < 2*(2*l)) :
    line (rebuild h l s f g) k t =
      transform h (2*(2*l)) s (rowsProduct h (2*(2*l)) s (block l f) (block l g)) k t := by
  unfold line rebuild
  rw [applyRows_at hk ht]
  apply transform_congr (by omega)
  intro i hi j hj
  rw [lookup _ hi hj,frequency_eq s f g hi]

theorem decode_rebuild (d l s : Nat) (hs : 2^d*s=2*(2*l)) (f g : Nat → Int) :
    decode (2^d) l (rebuild (2^d) l s f g) = cyclic ((2^d)*l) f g := by
  have ph : 0 < 2^d := Nat.pow_pos (by decide)
  rw [← assemble (2^d) l ph]
  funext z
  apply total_congr
  intro k hk
  apply total_congr
  intro t ht
  have et := List.mem_range.mp ht
  have eq : read (2^d) l (line (rebuild (2^d) l s f g)) k t = combined (2^d) l f g k t := by
    unfold read
    rw [rebuild_at s f g (Nat.mod_lt _ ph) (by omega : t < 2*(2*l)),
      rebuild_at s f g (Nat.mod_lt _ ph) (by omega : t+2*l < 2*(2*l))]
    exact recover d l s hs f g (List.mem_range.mp hk) et
  rw [eq]

end MSSC.Shifts
