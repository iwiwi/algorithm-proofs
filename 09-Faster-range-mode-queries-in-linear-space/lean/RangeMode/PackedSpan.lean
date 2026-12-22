module

public import RangeMode.PackedLow

@[expose] public section

/-! One contiguous memory and the aligned part of a real query. -/
namespace RangeMode.Packed.Plan
open Thin Fringe Interior

def bodyWith (z : Plan) (shelf : Shelf z) (n : Nat) :=
  Positions.words n + (z.D + (z.highSpace + shelf.cells))
def body (z : Plan) := z.bodyWith z.basic
def words (z : Plan) (n : Nat) := 64+z.body n

def buildWith (z : Plan) (shelf : Shelf z) (A : List Nat) : Mem :=
  append (Positions.words A.length) (Positions.write A)
    (append z.D (fun k => z.keyAt A k)
      (append z.highSpace (z.highMem (z.matrix A)) (shelf.emit A)))

def build (z : Plan) := z.buildWith z.basic

theorem size (z : Plan) (n : Nat) : z.words n ≤ 64+5*n+66*z.N := by
  have hx := z.high_size
  have hd := z.dn
  dsimp only [words,body,bodyWith,basic,Positions.words]
  rw [z.low_size]; omega

def resolve (z : Plan) (shelf : Shelf z) (a : Positions.Access) (low : Mem) (n i j : Nat)
    (big : Work Best) : Work Best :=
  let cap := z.capped shelf low i j
  Work.charge (64+big.time+cap.time)
    (if cap.val ≤ big.val.freq then ⟨big.val,4⟩
     else Work.charge 160 (Interior.restore a n z.b i (shelf.read low i cap.val) cap.val))

theorem resolve_spec {z : Plan} {shelf : Shelf z} {A : List Nat} {a : Positions.Access} {low : Mem}
    {i j : Nat} (ha : Positions.Correct A a)
    (hm : Agrees shelf.cells low (shelf.emit A)) (hi : i < z.Q) (hj : j < z.Q)
    (hr : j*z.B ≤ A.length) {big : Work Best}
    (fit : Fits (freq A (i*z.B) (j*z.B)) big.val)
    (hmax : max (min z.F (peak A (i*z.B) (j*z.B))) big.val.freq = peak A (i*z.B) (j*z.B))
    (ht : big.time ≤ 5140*z.B+468) :
    let out := z.resolve shelf a low A.length i j big
    Opt A (i*z.B) (j*z.B) out.val ∧ out.time ≤ 6000*z.B+1100 := by
  have hu := capped_ok hm hi hj
  have hs := z.capped_time shelf low i j
  have hb := z.room
  rw [z.f_pow,z.b_pow] at hmax
  rw [z.b_pow] at hr fit ht hb ⊢
  change max (Interior.raw A z.a z.b i j) big.val.freq = _ at hmax
  simp only [resolve,hu]
  split
  · exact ⟨⟨fit,by dsimp only [Work.charge]; omega⟩,by dsimp only [Work.charge]; omega⟩
  · have hp : 0 < Interior.raw A z.a z.b i j := by omega
    obtain ⟨hk,hv,hz⟩ := first_read_spec hm hi hj hp (Nat.le_refl _)
    have hopt : peak A (i*2^z.b) (j*2^z.b) = Interior.raw A z.a z.b i j := by omega
    obtain ⟨ho,hrc⟩ := restore_spec ha hr hp hopt hk hv hz
    exact ⟨ho,by dsimp only [Work.charge]; omega⟩

def interior (z : Plan) (shelf : Shelf z) (n : Nat) (mem : Mem) (i j : Nat) : Work Best :=
  let keys := view mem (Positions.words n)
  let data := view keys z.D
  let low := view data z.highSpace
  z.resolve shelf (Positions.read n mem) low n i j
    (z.high (fun k => (keys k).toNat) data i j)

theorem interior_spec {z : Plan} {shelf : Shelf z} {A : List Nat} {mem : Mem} {i j : Nat}
    (hn : A.length < z.Q*z.B) (hm : Agrees (z.bodyWith shelf A.length) mem (z.buildWith shelf A))
    (hij : i ≤ j) (hj : j < z.Q) (hr : j*z.B ≤ A.length) :
    let out := z.interior shelf A.length mem i j
    Opt A (i*z.B) (j*z.B) out.val ∧ out.time ≤ 6000*z.B+1100 := by
  let keys := view mem (Positions.words A.length)
  let data := view keys z.D
  let low := view data z.highSpace
  let big := z.high (fun k => (keys k).toNat) data i j
  have hk : Agrees z.D keys (fun k => z.keyAt A k) := left_part (right_part hm)
  have hc : Agrees z.highSpace data (z.highMem (z.matrix A)) := left_part (right_part (right_part hm))
  have hd : Agrees shelf.cells low (shelf.emit A) := right_part (right_part (right_part hm))
  have hi := Nat.lt_of_le_of_lt hij hj
  obtain ⟨⟨k,hx,he,hf⟩,ht⟩ := high_spec (counts_actual hn) hc (fun k => (keys k).toNat) hi hj hij
  obtain ⟨hfit,hmax⟩ := cap_high hn hij hx
  have he' : big.val.key = z.keyAt A k := by
    change big.val.key = _ at he
    simp only [hk _ hx.1,Int.toNat_natCast] at he
    exact he
  refine resolve_spec (big := big) (Positions.read_correct (left_part hm)) hd hi hj hr ?_ ?_ ht
  · unfold Fits; rw [he',hf]; exact hfit
  · rw [hf]; exact hmax

end RangeMode.Packed.Plan
