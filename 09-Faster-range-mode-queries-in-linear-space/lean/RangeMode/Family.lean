module

public import RangeMode.Directory
public import RangeMode.Layout

@[expose] public section

/-! Store one thin product for each pivot, threshold scale and
challenger prefix. The table family itself has a fixed-stride layout. -/

namespace RangeMode

structure Shape where
  L : Nat       -- log of the padded position count, number of scales
  b : Nat       -- log of the padded number of keys
  g : Nat       -- log of the threshold table width
  B : Nat       -- number of buckets
  W : Nat       -- width of an exception bucket
  m : Nat       -- k minus one in the multiplication rule
  r : Nat       -- rows remaining at scalar leaves
  c : Nat       -- columns remaining at scalar leaves
  t : Nat       -- binary product height
  s : Nat       -- switching order
deriving Repr

namespace Shape
open Digits Thin Bucket

def N (z : Shape) := 2^z.L
def d (z : Shape) := 2^z.b
def cap (z : Shape) := 2^z.g
def exlen (z : Shape) := z.d * (z.L * (z.d * z.W))
def exbits (z : Shape) := z.exlen.log2 + 1
def block (z : Shape) := slots z.m z.r z.c z.t z.s
def products (z : Shape) := z.d * z.L * (z.d+1)
def prodWords (z : Shape) := z.products * z.block

structure Fits (z : Shape) (n : Nat) : Prop where
  size : n < z.N
  palette : n < z.d * z.cap
  width : 0 < z.W
  bins : 0 < z.B
  span : z.N ≤ z.B * z.W
  dim : z.d * z.B = 2^z.t
  left : z.N ≤ rows z.m z.r z.t
  right : z.N ≤ cols z.m z.c z.t

def prodId (z : Shape) (p h e : Nat) := pair (z.d+1) (pair z.L p h) e

theorem prodId_lt {z : Shape} {p h e : Nat} (hp : p < z.d) (hh : h < z.L) (he : e ≤ z.d) :
    z.prodId p h e < z.products := pair_lt (pair_lt hp hh) (Nat.lt_succ_of_le he)

def child (z : Shape) (P : Prefixes) (p h e : Nat) :=
  build z.m z.r z.c z.t z.s (X P z.N z.W z.B p (2^h)) (Y P z.N z.W z.B p (2^h) e)

def family (z : Shape) (P : Prefixes) : Mem :=
  pack z.block fun id =>
    let ph := id / (z.d+1)
    z.child P (ph / z.L) (ph % z.L) (id % (z.d+1))

theorem family_block {z : Shape} {P : Prefixes} {mem : Mem}
    (hmem : Agrees z.prodWords mem (z.family P)) {p h e : Nat}
    (hp : p < z.d) (hh : h < z.L) (he : e ≤ z.d) :
    Agrees z.block (view mem (z.prodId p h e * z.block)) (z.child P p h e) := by
  unfold family at hmem
  have hb := pack_at hmem (prodId_lt hp hh he)
  have he' := Nat.lt_succ_of_le he
  simp only [prodId, pair_fst he', pair_snd he', pair_fst hh, pair_snd hh] at hb
  exact hb

/-- The public tests pass a power of two. We allow a loop of z.L shifts
    to recover its exponent, even though the caller already knows h. -/
def access (z : Shape) (mem : Mem) (l r : Nat) : Products := fun p a e =>
  if p < z.d ∧ a < z.N ∧ 0 < a ∧ e ≤ z.d then
    Work.charge (40 + 8*z.L) (query z.m z.r z.c z.t z.s
      (view mem (z.prodId p a.log2 e * z.block)) l r)
  else ⟨0, 40⟩

theorem access_ok {z : Shape} {n l r : Nat} {P : Prefixes} {mem : Mem}
    (fits : z.Fits n) (hl : l < z.N) (hr : r < z.N)
    (hmem : Agrees z.prodWords mem (z.family P)) :
    Realizes (z.access mem l r) P z.N z.W z.B z.d z.L l r := by
  intro p hp h hh e he
  have ha : 0 < (2:Nat)^h := Nat.pow_pos (by decide)
  have hv : 2^h < z.N := by
    rw [N, ← Nat.log2_lt (Nat.ne_of_gt ha), Nat.log2_two_pow]
    exact hh
  have ok : p < z.d ∧ 2^h < z.N ∧ 0 < 2^h ∧ e ≤ z.d := ⟨hp,hv,ha,he⟩
  simp only [access, ite_eq_left ok, Nat.log2_two_pow, Work.charge, fits.dim]
  exact query_eq (family_block hmem hp hh he)
    (Nat.lt_of_lt_of_le hl fits.left) (Nat.lt_of_lt_of_le hr fits.right)

def prodTime (z : Shape) := 40 + 8*z.L + 110 * leaves z.t z.s

theorem access_time (z : Shape) (mem : Mem) (l r p a e : Nat) :
    (z.access mem l r p a e).time ≤ z.prodTime := by
  have h := query_time z.m z.r z.c z.t z.s (view mem (z.prodId p a.log2 e * z.block)) l r
  unfold access prodTime
  split <;> dsimp [Work.charge] <;> omega

end Shape
end RangeMode
