module

public import Convolution.Probe

@[expose] public section
set_option autoImplicit false

/-! Coefficients in a shared row. The left list has one record per suffix
and address, with no deduplication even for the zero displacement. -/

namespace MSSC

variable {A : Type}

theorem cyclic_atoms {M y : Nat} (hy : y < M) (l : List A) (x : A → Nat)
    (hx : ∀ a ∈ l, x a < M) (f : A → Int) (g : Int) (z : Nat) :
    cyclic M (fun i => total l (fun a => if x a = i then f a else 0))
      (fun i => if y = i then g else 0) z =
    total l (fun a => if (x a + y)%M = z then f a*g else 0) := by
  unfold cyclic
  have h (i : Nat) :
      (total (List.range M) fun j =>
        if (i+j)%M = z then total l (fun a => if x a = i then f a else 0) *
          (if y=j then g else 0) else 0) =
      (if (i+y)%M = z then total l (fun a => if x a = i then f a else 0) * g else 0) := by
    rw [total_single List.nodup_range (List.mem_range.mpr hy)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
  simp only [h]
  simp only [← total_mul_right,total_gate]
  rw [total_swap]
  apply total_congr
  intro a ha
  rw [total_single List.nodup_range (List.mem_range.mpr (hx a ha))]
  · simp
  · intro i _ hi; simp [Ne.symm hi]

namespace Probe

def rx (j : Probe) (w : Weights) (r : Pair) (a : Mask) :=
  res j.modulus (j.X (r.1++a) + phase w r.1)
def ry (j : Probe) (r : Pair) (b : Mask) := res j.modulus (j.Y (r.2++b))
def target (j : Probe) (w : Weights) (r : Pair) (s : Mask) :=
  res j.modulus (j.Z (cup r.1 r.2 ++ s) + phase w r.1 - j.e)

def leftKeys (j : Probe) := cross (cube j.d) (cube j.t)
def leftEntry (j : Probe) (c : Code) (w : Weights) (r : Pair) (u : Pair) : Point × Int :=
  let p := move c u.2 r
  ((u.1,j.rx w p u.1), j.coeff p.1 u.1)
def rightEntry (j : Probe) (r : Pair) (b : Mask) : Point × Int :=
  ((b,j.ry r b), j.G (r.2++b))
def left (j : Probe) (c : Code) (w : Weights) (r : Pair) : Matrix :=
  scatter (j.leftKeys.map (j.leftEntry c w r))
def right (j : Probe) (r : Pair) : Matrix :=
  scatter ((cube j.d).map (j.rightEntry r))
def product (j : Probe) (c : Code) (w : Weights) (r : Pair) :=
  ranked j.d j.modulus j.k (j.left c w r) (j.right r)

variable {j : Probe} {c : Code} {w : Weights} {r : Pair} {a b v s : Mask}

theorem left_at (ha : a ∈ cube j.d) (c : Code) (w : Weights) (r : Pair) :
    line (j.left c w r) a = fun i =>
      total (cube j.t) fun v =>
        if j.rx w (move c v r) a = i then j.coeff (move c v r).1 a else 0 := by
  funext i
  rw [line,left,scatter_apply,total_map,leftKeys,total_cross]
  rw [total_single (nodup_cube _) ha]
  · simp [leftEntry]
  · intro u _ hu; simp [leftEntry,hu]

theorem right_at (hb : b ∈ cube j.d) (r : Pair) :
    line (j.right r) b = fun i => if j.ry r b = i then j.G (r.2++b) else 0 := by
  funext i
  rw [line,right,scatter_apply,total_map]
  rw [total_single (nodup_cube _) hb]
  · simp [rightEntry]
  · intro u _ hu; simp [rightEntry,hu]

theorem left_same (j : Probe) (c : Code) (w : Weights) (r : Pair) (hv : v ∈ cube j.t) :
    j.left c w (move c v r) = j.left c w r := by
  funext z
  simp only [left,leftKeys,scatter_apply,total_map,total_cross]
  apply total_congr
  intro a _
  let f := fun u => if (j.leftEntry c w r (a,u)).1 = z then (j.leftEntry c w r (a,u)).2 else 0
  apply Eq.trans (b := total ((cube j.t).map (bxor v)) f)
  · rw [total_map]
    apply total_congr
    intro u hu
    have e : bxor u v = bxor v u := by
      apply List.ext_getElem (by simp [Nat.min_comm])
      intro i _ _
      simp [bxor]; exact Bool.xor_comm _ _
    simp only [f,leftEntry,move_mul c r ((mem_cube.mp hu).trans (mem_cube.mp hv).symm),e]
    rfl
  · exact total_perm (bxor_perm hv) f

theorem product_same (j : Probe) (c : Code) (w : Weights) (r : Pair) (hv : v ∈ cube j.t) :
    j.product c w (move c v r) = j.product c w r := by
  rw [product,left_same _ _ _ _ hv]
  rfl

theorem product_pair (j : Probe) (c : Code) (w : Weights) (r : Pair) (s : Mask)
    {u : Pair} (hu : u ∈ splits s) (hs : s.length = j.d) :
    cyclic j.modulus (line (j.left c w r) u.1) (line (j.right r) u.2) (j.target w r s) =
      total (cube j.t) fun v => j.item w (move c v r) r s u := by
  have ha := (cut_of_mem hu).len
  rw [left_at (mem_cube.mpr (ha.1.trans hs)),right_at (mem_cube.mpr (ha.2.trans hs))]
  rw [cyclic_atoms (M := j.modulus) (y := j.ry r u.2) (res_lt j.pos _) (cube j.t)
    (fun v => j.rx w (move c v r) u.1) (fun v _ => res_lt j.pos _)
    (fun v => j.coeff (move c v r).1 u.1)]
  apply total_congr
  intro v _
  have h : (j.rx w (move c v r) u.1 + j.ry r u.2)%j.modulus = j.target w r s ↔
      j.matchesAt w (move c v r) r s u := by
    unfold rx ry target matchesAt score
    rw [res_add j.pos,res_eq j.pos,move_snd]
    have e : j.X ((move c v r).1++u.1) + phase w (move c v r).1 + j.Y (r.2++u.2) -
        (j.Z (cup r.1 r.2 ++ s) + phase w r.1 - j.e) =
        j.X ((move c v r).1++u.1) + j.Y (r.2++u.2) - j.Z (cup r.1 r.2 ++ s) +
          j.e + phase w (move c v r).1 - phase w r.1 := by omega
    rw [e]
  simp only [item,weight,h,move_snd]

theorem product_eq (j : Probe) (c : Code) (w : Weights) {z : Cell} (hz : z ∈ j.domain) :
    j.product c w z.1 (z.2,j.target w z.1 z.2) = j.mixture c w z := by
  have hs := (mem_cells.mp hz).2
  rw [product,ranked_eq _ _ _ hs.1 hs.2,mixture]
  unfold shifted
  rw [total_swap (cube j.t)]
  exact total_congr fun _ hu => product_pair _ _ _ _ _ hu hs.1

end Probe
end MSSC
