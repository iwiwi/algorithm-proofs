module

public import Init

/-!
# Text representation of the exclusion certificate

Each record spans 2^b - 2^a consecutive codes with 0 ≤ a < b ≤ 46.
A fresh witness is encoded by the two digits a, b and its 32-digit
Lehmer rank in base 85. If the first two digits are b, a instead,
a positive third digit gives the distance back to a previous witness.
A zero third digit introduces a three-digit distance. All multi-digit
values are most significant digit first. Whitespace separates groups
of records.

This module is only a decompressor. The kernel checks the resulting
examples, costs, and interval coverage independently of the encoding.
-/

public section
namespace Shellsort.Text

def alphabet : String :=
  "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ.-:+=^!/*?&<>()[]{}%$#_"

/-- Convert the text to a sequence of base-85 digits. -/
def digits (s : String) : ByteArray := Id.run do
  let mut index := Array.replicate 256 (255 : UInt8)
  for j in [:85] do
    index := index.set! alphabet.toUTF8[j]!.toNat j.toUInt8
  let mut out := ByteArray.emptyWithCapacity s.utf8ByteSize
  for c in s.toUTF8 do
    if c > 32 then out := out.push index[c.toNat]!
  return out

def number (data : ByteArray) (pos len : Nat) : Nat := Id.run do
  let mut n := 0
  for i in [pos:pos+len] do n := 85*n + data[i]!.toNat
  return n

/-- Decode the lexicographic index of one permutation. -/
def unrank (rank : Nat) : ByteArray := Id.run do
  let mut n := rank
  let mut choices := ByteArray.emptyWithCapacity 48
  for k in [1:49] do
    choices := choices.push (n%k).toUInt8
    n := n/k
  let mut row := ByteArray.emptyWithCapacity 48
  let mut left : UInt64 := ((1 : UInt64) <<< 48)-1
  for i in [:48] do
    let mut v := left
    for _ in [:choices[47-i]!.toNat] do v := v &&& (v-1)
    let mark := v &&& (0-v)
    row := row.push (mark.toNat.log2).toUInt8
    left := left ^^^ mark
  return row

/-- Store all intervals as rows of six code bytes and 48 rank bytes. -/
def unpack (s : String) (n lo hi : Nat) : Option ByteArray := Id.run do
  let d := digits s
  let mut rows := ByteArray.emptyWithCapacity (54*n+6)
  let mut top := 0
  let mut code := lo
  for i in [:n] do
    if d.size < top+3 then return none
    let u := d[top]!.toNat
    let v := d[top+1]!.toNat
    top := top+2
    if u == v || max u v > 46 then return none
    for j in [:6] do rows := rows.push (code >>> (8*j)).toUInt8
    code := code + (1 <<< max u v) - (1 <<< min u v)
    if u < v then
      if d.size < top+32 then return none
      let a := unrank (number d top 32)
      top := top+32
      for c in a do rows := rows.push c
    else
      let mut dist := d[top]!.toNat
      top := top+1
      if dist == 0 then
        if d.size < top+3 then return none
        dist := number d top 3
        top := top+3
      if dist == 0 || i < dist then return none
      for j in [:48] do
        let rank := rows[54*(i-dist)+6+j]!
        rows := rows.push rank
  if d.size != top || code != hi then return none
  for j in [:6] do rows := rows.push (code >>> (8*j)).toUInt8
  return some rows

/-- Transpose rows so that one bit position is one entire example. -/
def bits (a : ByteArray) (n col shift : Nat) : Nat := Id.run do
  let mut out := 0
  let mut part : UInt64 := 0
  for i in [:n] do
    let k := n-1-i
    let v := (a[54*k+col]!.toUInt64 >>> shift.toUInt64) &&& 1
    part := (part <<< 1) ||| v
    if k%60 == 0 then
      out := (out <<< 60) ||| part.toNat
      part := 0
  return out

def columns (a : ByteArray) (n : Nat) : Array Nat := Id.run do
  let mut result := Array.emptyWithCapacity (46+6*48)
  for j in [:46] do
    result := result.push (bits a (n+1) (j/8) (j%8))
  for j in [:48] do
    for k in [:6] do result := result.push (bits a n (6+j) k)
  return result

end Shellsort.Text
