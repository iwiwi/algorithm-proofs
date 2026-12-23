module

public import Diameter.RingBands

@[expose] public section

/-!
# Packing levels into dyadic scales

In scale j a pair consisting of a run index i and the depth
offset in [0, 2^j) is a single number below twice the face
length. The extra copy handles an incomplete final run.
-/

namespace Diameter.Padding

open Planar.QCircuit CycleRanks

theorem log_exact {d j : Nat} (lo : 2^j ≤ d) (hi : d < 2^j*2) : d.log2 = j := by
  have p : d ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo)
  have a : j ≤ d.log2 := (Nat.le_log2 p).mpr lo
  have b : ¬ j+1 ≤ d.log2 := by rw [Nat.le_log2 p,Nat.pow_succ];omega
  omega

namespace Record

variable {F D : Type} {s : D → D} {a : D → F} {l : F → Nat} {h k : Nat}

structure Cell (F : Type) where
  x : F
  j : Nat
  v : Nat
  deriving DecidableEq

def depth (p : Cell F) := 2^p.j + p.v % 2^p.j
def run (p : Cell F) := p.v / 2^p.j

def Good (l : F → Nat) (p : Cell F) :=
  depth p ≤ l p.x / 2 ∧ run p < width (l p.x) (depth p)

instance (p : Cell F) : Decidable (Good l p) := by unfold Good;infer_instance

theorem pos (p : Cell F) : 0 < depth p :=
  Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) (Nat.le_add_right ..)

theorem lg (p : Cell F) : (depth p).log2 = p.j := by
  apply log_exact (Nat.le_add_right ..)
  have q := Nat.mod_lt p.v (Nat.pow_pos (n:=p.j) (by decide : 0 < 2))
  omega

def ring (p : Cell F) (ok : Good l p) : Ring l :=
  ⟨⟨p.x,depth p,run p,ok.1,ok.2⟩,pos p⟩

def pack (r : Ring l) : Cell F :=
  let d := r.val.depth
  ⟨r.val.face,d.log2,r.val.i*stride d+(d-stride d)⟩

theorem pack_eq (r : Ring l) :
    depth (pack r) = r.val.depth ∧ run (pack r) = r.val.i := by
  let d := r.val.depth
  let b := stride d
  have low : b ≤ d := Nat.log2_self_le (Nat.ne_of_gt r.property)
  have high : d < b*2 := by
    have t : d < 2^(d.log2+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at t
    exact t
  have top : d-b < b := by omega
  have l : (pack r).v/2^(pack r).j = r.val.i := by
    change (r.val.i*b+(d-b))/b = _
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (stride_pos d),Nat.div_eq_of_lt top,Nat.zero_add]
  have q := Nat.div_add_mod (pack r).v (2^(pack r).j)
  rw [l,Nat.mul_comm] at q
  change r.val.i*b+(pack r).v%b = r.val.i*b+(d-b) at q
  exact ⟨show b+(pack r).v%b = d by omega,l⟩

theorem valid (r : Ring l) : Good l (pack r) := by
  rw [Good,(pack_eq r).1,(pack_eq r).2]
  exact ⟨r.val.bound,r.val.fits⟩

theorem unpack (p : Cell F) (ok : Good l p) : pack (ring p ok) = p := by
  have a : (depth p).log2 = p.j := lg p
  have b : stride (depth p) = 2^p.j := congrArg (fun e => 2^e) a
  change Cell.mk p.x (depth p).log2 (run p*stride (depth p)+(depth p-stride (depth p))) = p
  rw [a,b,depth,Nat.add_sub_cancel_left,run,Nat.mul_comm,Nat.div_add_mod]

theorem unring (r : Ring l) : ring (pack r) (valid r) = r :=
  Subtype.ext (Coord.eq rfl (pack_eq r).1 (pack_eq r).2)

theorem small (r : Ring l) : (pack r).v < 2*l (pack r).x := by
  let d := r.val.depth
  have p : 0 < l r.val.face := by have := r.val.bound; have := r.property; omega
  have q := (index_iff p).mp r.val.fits
  change r.val.i*stride d+(d-stride d) < 2*l r.val.face
  have b : d ≤ l r.val.face / 2 := r.val.bound
  unfold d at *
  omega

abbrev Space (D : Type) (k : Nat) := D × (Fin (k+1) × Bool)

variable (C : Chart s a h)

def data (z : Space D k) : Cell F :=
  ⟨a z.1,z.2.1,if z.2.2 then C.pos z.1+C.len (a z.1) else C.pos z.1⟩

def digit (p : Cell F) (cap : h ≤ 2^k) (ok : Good C.len p) : Fin (k+1) :=
  ⟨p.j,by
    rw [←lg p]
    have l := (C.limit p.x).2
    rw [←Nat.log2_two_pow (n:=k)]
    exact Nat.lt_succ_of_le (Carve.logmono (by have := ok.1;omega))⟩

def entry (p : Cell F) (cap : h ≤ 2^k) (ok : Good C.len p) : Space D k :=
  let z := C.len p.x
  let b := decide (z ≤ p.v)
  (C.get p.x (if b then p.v-z else p.v),digit C p cap ok,b)

theorem retrieve (p : Cell F) (cap : h ≤ 2^k) (ok : Good C.len p) :
    data C (entry C p cap ok) = p := by
  have m := small (ring p ok)
  rw [unpack] at m
  by_cases e : C.len p.x ≤ p.v
  · obtain ⟨a1,a2⟩ := C.right p.x (p.v-C.len p.x) (by omega)
    simp [data,entry,e,a1,a2,digit,Nat.sub_add_cancel]
  obtain ⟨a1,a2⟩ := C.right p.x p.v (by omega)
  simp [data,entry,e,a1,a2,digit]

theorem identify (z : Space D k) (cap : h ≤ 2^k) (ok : Good C.len (data C z)) :
    entry C (data C z) cap ok = z := by
  obtain ⟨d,j,b⟩ := z
  have l := C.fits d
  cases b <;> simp [data,entry,digit,C.left,Nat.not_le.mpr l]

end Record
end Diameter.Padding
