module

public import RangeMode.RiseSearch

@[expose] public section

namespace RangeMode.Rise
open Probe Packed Thin Digits Deep

namespace Codec

def data (z : Codec) (f : Vec) (g : Nat) : Mem :=
  fun i =>
    if i = 0 then rank f (g*z.page)
    else if i = 1 then f (g*z.page)
    else if i = 2 then z.idAt f (rank f (g*z.page))
    else if i = 3 then encode z.page z.w (z.shift f g)
    else encode z.w z.w (z.many f g)

def words (z : Codec) := z.h*5 + ((z.h+3)+(z.h+3))
def image (z : Codec) (f : Vec) : Mem :=
  append (z.h*5) (pack 5 (z.data f))
    (append (z.h+3) (stream z.w z.page (z.spot f)) (stream z.w z.cap (z.extra f)))

def subrank (z : Codec) (t a h : Mem) (i : Nat) :=
  let j := z.level i
  let l := (h 0).toNat + lane z.page (h 3).toNat j
  let n := lane z.w (h 4).toNat j
  z.measure t a i l n

theorem subrank_ok {z : Codec} {f : Vec} {i : Nat} {t a h : Mem}
    (hf : Row f z.B z.F) (hi : i < z.Q)
    (ht : Agrees (entries z.w z.page) t (table z.w z.page))
    (ha : Agrees (z.h+3) a (stream z.w z.page (z.spot f)))
    (hh : Agrees 5 h (z.data f (i/z.page))) :
    z.subrank t a h i = rank f i := by
  have hj : z.level i < z.w := Nat.mod_lt _ z.hw
  have hs := read_lane (n := z.w) (fun j hj => shift_lt f (i/z.page) (z := z) (j := j) hj) hj
  have hm := read_lane (n := z.w) (fun j _ => z.many_lt f (i/z.page) j) hj
  have hm' := z.many_lt f (i/z.page) (z.level i)
  have hl : rank f (i/z.page*z.page) + z.shift f (i/z.page) (z.level i) = rank f (z.row i) := by
    rw [shift, z.small_eq]; exact Nat.add_sub_of_le (rank_mono f _ _ (cuts hi).1)
  dsimp only [subrank]
  rw [hh 0 (by decide),hh 3 (by decide),hh 4 (by decide)]
  simp only [data, show (3:Nat) ≠ 0 by decide, show (4:Nat) ≠ 0 by decide,
    show (3:Nat) ≠ 1 by decide, show (4:Nat) ≠ 1 by decide, show (3:Nat) ≠ 2 by decide,
    show (4:Nat) ≠ 2 by decide, show (4:Nat) ≠ 3 by decide,ite_true,ite_false,
    Int.toNat_natCast,hs,hm,hl]
  apply measure_ok hf hi ht ha rfl _ hm'
  rw [many,z.small_eq]
  rfl

/-- The query returns the current height and its first arrival. -/
def access (z : Codec) (t m : Mem) (i : Nat) : Work (Nat × Nat) :=
  let h := view m (i/z.page*5)
  let a := view m (z.h*5)
  let c := view a (z.h+3)
  let q := z.subrank t a h i
  let v := (h 1).toNat
  ⟨if q = (h 0).toNat then (v,(h 2).toNat)
    else (v+read z.w z.cap c q, z.start i+read z.w z.page a q), 256⟩

theorem access_ok {z : Codec} {f : Vec} {t m : Mem} {i : Nat}
    (hf : Row f z.B z.F) (hi : i < z.Q)
    (ht : Agrees (entries z.w z.page) t (table z.w z.page))
    (hm : Agrees z.words m (z.image f)) :
    (z.access t m i).val = (f i, threshold z.Q f (f i)) := by
  let h := view m (i/z.page*5)
  let a := view m (z.h*5)
  let c := view a (z.h+3)
  have hh : Agrees 5 h (z.data f (i/z.page)) :=
    pack_at (left_part hm) ((Nat.div_lt_iff_lt_mul z.pp).mpr hi)
  have ha : Agrees (z.h+3) a (stream z.w z.page (z.spot f)) := left_part (right_part hm)
  have hc : Agrees (z.h+3) c (stream z.w z.cap (z.extra f)) := right_part (right_part hm)
  have h₀ : (h 0).toNat = rank f (z.start i) :=
    Eq.trans (congrArg Int.toNat (hh 0 (by decide))) (Int.toNat_natCast _)
  have h₁ : (h 1).toNat = f (z.start i) :=
    Eq.trans (congrArg Int.toNat (hh 1 (by decide))) (Int.toNat_natCast _)
  have h₂ : (h 2).toNat = z.idAt f (rank f (z.start i)) :=
    Eq.trans (congrArg Int.toNat (hh 2 (by decide))) (Int.toNat_natCast _)
  have hq := subrank_ok hf hi ht ha hh
  change (if z.subrank t a h i = (h 0).toNat then ((h 1).toNat,(h 2).toNat)
    else ((h 1).toNat+read z.w z.cap c (z.subrank t a h i),
      z.start i+read z.w z.page a (z.subrank t a h i))) = _
  rw [hq,h₀,h₁,h₂]
  split
  · rename_i he
    rw [← he,← hf.equal he]
    exact Prod.ext rfl (hf.first i z.Q)
  · rename_i he
    have hh' := rank_mono f _ _ (z.inside i).1
    have hlt : rank f i < (z.h+3)*z.w := by
      rw [Nat.add_mul]; have := z.hw
      have hu := hf.at_most i; unfold F at hu; omega
    rw [stream_at (extra_lt hf) hc hlt,stream_at (z.spot_lt f) ha hlt]
    exact retrieve hf hi (by omega)

end Codec

end RangeMode.Rise
