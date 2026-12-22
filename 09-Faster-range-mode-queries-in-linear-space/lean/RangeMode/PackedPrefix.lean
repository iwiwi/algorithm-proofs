module

public import RangeMode.PackedWord

@[expose] public section

/-! Random access to an individual exact prefix count and to a packed
word of bounded increments at the same endpoint. -/
namespace RangeMode.Packed
open Probe Corner Thin Digits

theorem telescope {x : Nat → Nat} (hx : ∀ i, x i ≤ x (i+1)) (n : Nat) :
    x 0 + total n (fun i => x (i+1) - x i) = x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,← Nat.add_assoc,ih,Nat.add_sub_of_le (hx n)]

namespace Plan

def chunk (z : Plan) (P : Prefixes) : Rows := fun r u =>
  P (r%z.D) (r/z.D*z.W+u)

theorem chunk_at {z : Plan} {k : Nat} (hk : k < z.D) (P : Prefixes) (g u : Nat) :
    z.chunk P (pair z.D g k) u = P k (g*z.W+u) := by
  simp only [chunk,pair_fst hk,pair_snd hk]

theorem chunk_mass {z : Plan} {P : Prefixes} (h : z.Counts P) :
    total (z.G*z.D) (Blocks.delta (z.chunk P) z.W) * z.W ≤ z.Q*z.B*z.W := by
  apply Nat.mul_le_mul_right
  rw [grid_total,total_flip]
  apply Nat.le_trans _ h.mass
  apply total_le; intro k hk
  have he := telescope (x := fun g => P k (g*z.W))
    (fun g => h.mono _ hk _ _ (Nat.mul_le_mul_right _ (Nat.le_succ g))) z.G
  rw [z.grid]
  apply Nat.le_trans _ (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq he))
  apply total_le; intro g _
  rw [Blocks.delta,chunk_at hk,chunk_at hk,Nat.succ_mul,Nat.add_zero]
  exact Nat.le_refl _

def increments (z : Plan) (P : Prefixes) (i g : Nat) :=
  z.word (fun l => z.inc P i (pair z.t g l))

def prefixSpace (z : Plan) := Blocks.words (z.G*z.D) (z.Q*z.B) + z.Q*z.B

def prefixMem (z : Plan) (P : Prefixes) :=
  append (Blocks.words (z.G*z.D) (z.Q*z.B))
    (Blocks.index (z.chunk P) (z.G*z.D) z.W z.W)
    (pack z.B (fun i g => z.increments P i g))

def incRead (z : Plan) (m : Mem) (i g : Nat) :=
  (view m (Blocks.words (z.G*z.D) (z.Q*z.B)) (pair z.B i g)).toNat

def diffRead (z : Plan) (m : Mem) (i k : Nat) :=
  z.unpack (z.incRead m i (k/z.t)) (k%z.t)

def preRead (z : Plan) (m : Mem) : Prefixes := fun k i =>
  Blocks.read m (z.G*z.D) z.W z.W (pair z.D (z.macroOf i) k) (i%z.W) (z.diffRead m i k)

theorem prefix_payload (z : Plan) : z.prefixSpace ≤ 4*(z.Q*z.B) := by
  have := z.clump
  rw [prefixSpace,Blocks.words]; omega

theorem prefix_size (z : Plan) : z.prefixSpace ≤ 4*z.N := by
  have := z.mw
  have h := z.sq_le
  rw [prefixSpace,Blocks.words]
  omega

theorem incRead_ok {z : Plan} {P : Prefixes} {m : Mem}
    (hm : Agrees z.prefixSpace m (z.prefixMem P)) {i g : Nat}
    (hi : i < z.Q) (hg : g < z.B) :
    z.incRead m i g = z.increments P i g := by
  have he := right_part hm _ (pair_lt hi hg)
  simp only [incRead,he,pack,pair_snd hg,pair_fst hg,Int.toNat_natCast]

theorem increments_fit (z : Plan) (P : Prefixes) (i k : Nat) : z.inc P i k < z.radix :=
  Nat.lt_of_le_of_lt (z.inc_bound _ _ _) z.wide.1

theorem diffRead_ok {z : Plan} {P : Prefixes} {m : Mem}
    (hm : Agrees z.prefixSpace m (z.prefixMem P)) {i k : Nat}
    (hi : i < z.Q) (hk : k < z.D) : z.diffRead m i k = z.inc P i k := by
  have hg : k/z.t < z.B := (Nat.div_lt_iff_lt_mul z.tpos).mpr (by rwa [← z.d_eq])
  rw [diffRead,incRead_ok hm hi hg,increments,unpack_word (fun _ _ => z.increments_fit _ _ _)
    (Nat.mod_lt k z.tpos),Rule.pair_eta]

theorem preRead_ok {z : Plan} {P : Prefixes} {m : Mem} (h : z.Counts P)
    (hm : Agrees z.prefixSpace m (z.prefixMem P)) {i k : Nat}
    (hi : i < z.Q) (hk : k < z.D) : z.preRead m k i = P k i := by
  have he : z.macroOf i*z.W+i%z.W = i := Nat.div_add_mod' i z.W
  let r := pair z.D (z.macroOf i) k
  have hv : z.chunk P r (i%z.W) = P k i := by rw [chunk_at hk,he]
  have ha : z.chunk P r 0 ≤ z.chunk P r (i%z.W) := by
    rw [chunk_at hk,hv,Nat.add_zero]
    exact h.mono k hk _ _ (z.segment i).1
  have hb : z.chunk P r (i%z.W) ≤ z.chunk P r z.W := by
    rw [chunk_at hk,chunk_at hk]
    exact h.mono k hk _ _ (Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt i z.wp)) _)
  have hx : Blocks.inc (z.chunk P) z.W r (i%z.W) = z.inc P i k := by
    rw [Blocks.inc,Blocks.delta,hv,chunk_at hk,Nat.add_zero]; rfl
  rw [preRead,diffRead_ok hm hi hk,← hx]
  exact (Blocks.read_eq (left_part hm) z.wp (chunk_mass h)
    (pair_lt (macro_lt hi) hk) (Nat.mod_lt i z.wp) ha hb).trans hv

end Plan
end RangeMode.Packed
