module

public import Convolution.Stream.Evaluate

@[expose] public section
set_option autoImplicit false

namespace MSSC

/-- Along with every minimum, return the smallest numeric index of
a submask attaining it. The two flat output lists use signed integers. -/
def LeastWitness (n : Nat) (f g h w : List Int) : Prop :=
  w.length = 2^n ∧ ∀ S < 2^n,
    let value := fun T => f.getD T 0 + g.getD (S-T) 0
    ∃ T ≤ S, T &&& S = T ∧ w.getD S 0 = (T : Int) ∧ h.getD S 0 = value T ∧
      ∀ U ≤ S, U &&& S = U → h.getD S 0 = value U → T ≤ U

namespace Witness
variable {n b j : Nat} {f g z : List Int}

/-- The least-index rule is encoded in the low n bits. The quotient
uses Euclidean division even when the minimum is negative. -/
def radix (n : Nat) : Int := ((2^n : Nat) : Int)

def left (n : Nat) (f : List Int) :=
  ((List.range (2^n)).zip f).map (fun p => radix n * p.2 + (p.1 : Int))

def right (n : Nat) (g : List Int) := g.map (fun a => radix n * a)
def high (n : Nat) (z : List Int) := z.map (fun a => a / radix n)
def low (n : Nat) (z : List Int) := z.map (fun a => a % radix n)

theorem radix_pos (n : Nat) : 0 < radix n := Int.natCast_pos.mpr (Nat.pow_pos (by decide))

theorem packed_abs {x : Int} (hx : x.natAbs < 2^b) (hj : j < 2^n) :
    (radix n * x + (j : Int)).natAbs < 2^(n+b) := by
  apply Nat.lt_of_le_of_lt (Int.natAbs_add_le ..)
  rw [radix,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Nat.pow_add]
  have h := Nat.mul_le_mul_left (2^n) hx
  rw [Nat.mul_succ] at h
  omega

theorem left_fits (h : BlockFits n b f) : BlockFits n (n+b) (left n f) := by
  refine ⟨by simp [left,h.1],?_⟩
  intro a ha
  obtain ⟨⟨j,x⟩,hm,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hj,hx⟩ := List.of_mem_zip hm
  exact packed_abs (h.2 _ hx) (List.mem_range.mp hj)

theorem right_fits (h : BlockFits n b g) : BlockFits n (n+b) (right n g) := by
  refine ⟨by simp [right,h.1],?_⟩
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  simpa only [Int.natCast_zero,Int.add_zero] using
    packed_abs (h.2 _ hx) (show 0 < 2^n from Nat.pow_pos (by decide))

theorem at_map {α : Type} {l : List α} (d : α) (φ : α → Int) (hj : j < l.length) :
    (l.map φ).getD j 0 = φ (l.getD j d) := by
  simp [List.getD_eq_getElem?_getD,hj]

theorem at_left (hf : f.length = 2^n) (hj : j < 2^n) :
    (left n f).getD j 0 = radix n * f.getD j 0 + (j : Int) := by
  have h : j < ((List.range (2^n)).zip f).length := by simp [hf,hj]
  have k : j < f.length := hf.symm ▸ hj
  rw [left,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem k,Option.map_some,Option.getD_some,
    Option.getD_some,List.getElem_zip,List.getElem_range]

theorem combine (hf : f.length = 2^n) (hg : g.length = 2^n)
    {s : Nat} (hs : s < 2^n) (hj : j ≤ s) :
    (left n f).getD j 0 + (right n g).getD (s-j) 0 =
    radix n * (f.getD j 0 + g.getD (s-j) 0) + (j : Int) := by
  rw [at_left hf (by omega),right,at_map 0 _ (by omega),Int.mul_add,Int.add_right_comm]

theorem unpack (x : Int) (hj : j < 2^n) :
    (radix n * x + (j : Int)) / radix n = x ∧
    (radix n * x + (j : Int)) % radix n = (j : Int) := by
  have h : (j : Int) < radix n := Int.ofNat_lt.mpr hj
  rw [Int.mul_add_ediv_left _ _ (Int.ne_of_gt (radix_pos _)),Int.mul_add_emod_self_left,
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) h,Int.add_zero,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) h]
  exact ⟨rfl,rfl⟩

end Witness
end MSSC
