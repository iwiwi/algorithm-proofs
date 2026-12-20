module

public import Init

/-!
# Generating proposed upper labels

This is an ordinary, pure calculation. The upper proof never assumes these
answers are right. It checks the Bellman inequalities for every state using
different code. No part of this module is in the theorem's proof term.

There are nine digits, one for each residue at gap 9. We first cache the
charges of a marked key through gaps 7, 4, 1 for each possible vector of
nine heights. Then we take maxima in increasing mixed-radix order. The
final step writes the ten bits of each label into separate columns.
-/

public section
namespace Shellsort.Hints

/-- Number of set bits in a 64-bit mask. -/
@[inline] def pop (m : UInt64) : Nat :=
  let u : UInt64 := m - ((m >>> 1) &&& 0x5555555555555555)
  let u : UInt64 := (u &&& (0x3333333333333333 : UInt64)) + ((u >>> 2) &&& (0x3333333333333333 : UInt64))
  let u : UInt64 := (u + (u >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((u * 0x0101010101010101) >>> 56).toNat

@[inline] def bit (p : Nat) : UInt64 := 1 <<< p.toUInt64

def chain (d r k : Nat) : UInt64 := Id.run do
  let mut m : UInt64 := 0
  for j in [:k] do
    m := m ||| bit (r + d*j)
  return m

/-- For gap d, all positions of each chain and its first k positions. -/
structure Gap where
  all : Array UInt64
  first : Array UInt64

def gaps (d : Nat) : Gap := Id.run do
  let mut all := Array.emptyWithCapacity 48
  let mut first := Array.emptyWithCapacity (d*16)
  for p in [:48] do
    let r := p%d
    all := all.push (chain d r (1+(47-r)/d))
  for r in [:d] do
    for k in [:16] do
      first := first.push (chain d r (min k (1+(47-r)/d)))
  return ⟨all, first⟩

@[inline] def pack (a : Gap) (d : Nat) (s : UInt64) : UInt64 := Id.run do
  let mut out : UInt64 := 0
  for r in [:d] do
    let k := pop (a.all[r]! &&& s)
    out := out ||| a.first[16*r+k]!
  return out

@[inline] def charge (p d : Nat) (m : UInt64) : Nat :=
  p/d - (pop (m &&& (bit p - 1)) - 1)

@[inline] def later (a b : Gap) (p : Nat) (s t u : UInt64) : Nat :=
  let m := s &&& a.all[p]!
  let q := p%7 + 7*(pop m-1)
  let n := t &&& b.all[q]!
  let r := q%4 + 4*(pop n-1)
  charge p 7 m + charge q 4 n + charge r 1 u

/-- This table has 7^3 6^6 rows and nine byte-sized entries per row. -/
def charges (rows : Nat) : ByteArray := Id.run do
  let a := gaps 7
  let b := gaps 4
  let h := gaps 9
  let mut out := ByteArray.emptyWithCapacity (rows * 9)
  for k in [:rows] do
    let mut s : UInt64 := 0
    let mut z := k
    for r in [:9] do
      let base := if r < 3 then 7 else 6
      s := s ||| h.first[16*r+z%base]!
      z := z/base
    let t := pack a 7 s
    let u := pack b 4 t
    let mut j := k
    for r in [:9] do
      let base := if r < 3 then 7 else 6
      let v := j%base
      let fee := if v == 0 then 0 else later a b (r+9*(v-1)) s t u
      out := out.push fee.toUInt8
      j := j/base
  return out

/-- Shift in each predecessor address, contribution to the row address
of the charge vector, and data needed to bound the gap-9 loss. -/
structure Digit where
  start : Nat
  target : Nat
  row : Nat
  x : Nat
  y : Nat
  penalty : Nat
deriving Inhabited

def column (r step : Nat) : Array Digit := Id.run do
  let weight := fun i => 7^(min i 3) * 6^(i-3)
  let mut a := Array.emptyWithCapacity 10
  for x in [:2+(25-r)/9] do
    for y in [:min (x+1) (2+(21-r)/9)] do
      let dx := if y < x then x*step else 0
      let dy := if y > 0 then step else 0
      let row := x*weight r + y*weight ((r+8)%9)
      let loss := if 4 ≤ r ∧ r ≤ 7 ∧ y = 2 then 1 else 0
      a := a.push ⟨dx,dy,row,x,y,loss⟩
  return a

@[inline] def read (a : ByteArray) (i : Nat) : Nat :=
  a[2*i]!.toNat + a[2*i+1]!.toNat * 256

/-- Incorporate an incoming start and an incoming target for this digit. -/
@[inline] def advance (dp fee : ByteArray) (s base r : Nat)
    (d prev : Digit) (best : Nat) : Nat :=
  let best := if d.start == 0 then best else
    max best (read dp (s-d.start) + 2*fee[base+r]!.toNat - 2*d.penalty)
  if d.target == 0 then best else
    max best (read dp (s-d.target) + 2*fee[base+(r+8)%9]!.toNat - 2*(prev.x-1))

def labels (n : Nat) (fee : ByteArray) : ByteArray := Id.run do
  let c0 := column 0 1
  let c1 := column 1 10
  let c2 := column 2 100
  let c3 := column 3 1000
  let c4 := column 4 10000
  let c5 := column 5 90000
  let c6 := column 6 810000
  let c7 := column 7 7290000
  let c8 := column 8 65610000
  let mut dp := ByteArray.emptyWithCapacity (2*n)
  dp := (dp.push 255).push 0
  for s in [1:n] do
    let d0 := c0[s%10]!
    let d1 := c1[s/10%10]!
    let d2 := c2[s/100%10]!
    let d3 := c3[s/1000%10]!
    let d4 := c4[s/10000%9]!
    let d5 := c5[s/90000%9]!
    let d6 := c6[s/810000%9]!
    let d7 := c7[s/7290000%9]!
    let d8 := c8[s/65610000]!
    let base := 9 * (d0.row + d1.row + d2.row + d3.row + d4.row +
                       d5.row + d6.row + d7.row + d8.row)
    let b := advance dp fee s base 0 d0 d8 0
    let b := advance dp fee s base 1 d1 d0 b
    let b := advance dp fee s base 2 d2 d1 b
    let b := advance dp fee s base 3 d3 d2 b
    let b := advance dp fee s base 4 d4 d3 b
    let b := advance dp fee s base 5 d5 d4 b
    let b := advance dp fee s base 6 d6 d5 b
    let b := advance dp fee s base 7 d7 d6 b
    let b := advance dp fee s base 8 d8 d7 b
    let v := if d0.x = 0 ∧ 0 < d3.y ∧ 2 ≤ d2.x+d3.y then b-b%2 else b
    dp := (dp.push v.toUInt8).push (v/256).toUInt8
  return dp

/-- Gather one bit from each of eight bytes. -/
@[inline] def extract (b : ByteArray) (i j : Nat) : UInt8 :=
  let a := b[i]!.toUInt64 ||| (b[i+2]!.toUInt64 <<< 8) |||
      (b[i+4]!.toUInt64 <<< 16) ||| (b[i+6]!.toUInt64 <<< 24) |||
      (b[i+8]!.toUInt64 <<< 32) ||| (b[i+10]!.toUInt64 <<< 40) |||
      (b[i+12]!.toUInt64 <<< 48) ||| (b[i+14]!.toUInt64 <<< 56)
  let m := (a >>> j.toUInt64) &&& 0x0101010101010101
  ((m * 0x0102040810204080) >>> 56).toUInt8

def page (dp : ByteArray) (t : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 1012500
  for j in [:10] do
    let base := 1620000*t+j/8
    for k in [:101250] do
      out := out.push (extract dp (base+16*k) (j%8))
  return out

end Shellsort.Hints

namespace Shellsort.Hints

/-- Read a little-endian column using bounded shifts in a balanced tree. -/
def readChunk (b : ByteArray) (i n : Nat) : Nat := Id.run do
  let mut v := 0
  for k in [:n] do
    v := v <<< 8 ||| b[i+n-1-k]!.toNat
  return v

def readColumn (b : ByteArray) (i n : Nat) : Nat → Nat
  | 0 => readChunk b i n
  | k+1 =>
    let half := n/2
    readColumn b i half k ||| (readColumn b (i+half) (n-half) k <<< (8*half))

end Shellsort.Hints
