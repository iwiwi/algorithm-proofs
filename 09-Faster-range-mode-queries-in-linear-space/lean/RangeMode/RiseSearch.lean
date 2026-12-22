module

public import RangeMode.RisePage

@[expose] public section

namespace RangeMode.Rise
open Probe Packed Thin Digits Deep

namespace Codec

theorem id_range {z : Codec} {f : Vec} {i u : Nat} (hi : i < z.Q)
    (hl : rank f (z.start i) < u) (hu : u ≤ rank f (z.tail i)) :
    z.start i < z.idAt f u ∧ z.idAt f u < z.start i + z.page ∧
    z.start (z.idAt f u) = z.start i := by
  obtain ⟨h₁,h₂,_,h₃,h₄⟩ := cuts hi
  have ht : z.idAt f u ≤ z.tail i :=
    (pos_ok (Nat.lt_of_lt_of_le h₃ h₄) _).mpr hu
  have hg : ¬ z.idAt f u ≤ z.start i :=
    fun hx => Nat.not_le.mpr hl ((pos_ok (Nat.lt_of_le_of_lt (Nat.le_trans h₁ h₂) hi) _).mp hx)
  exact ⟨by omega,by omega,z.section_eq (by omega : z.start i ≤ _) (by omega)⟩

theorem test {z : Codec} {f : Vec} {i u : Nat} (hi : i < z.Q)
    (hl : rank f (z.start i) < u) (hu : u ≤ rank f (z.tail i)) :
    z.spot f u ≤ i%z.page ↔ u ≤ rank f i := by
  have hx := (id_range hi hl hu).2.2
  have hs : z.start i + z.spot f u = z.idAt f u := by
    rw [← hx]; exact Nat.div_add_mod' _ _
  have hb : z.start i + i%z.page = i := Nat.div_add_mod' _ _
  have ht : z.idAt f u ≤ i ↔ u ≤ rank f i := pos_ok hi u
  omega

def measure (z : Codec) (t a : Mem) (i l n : Nat) :=
  l + runCount z.w z.page t a (l+1) n (i%z.page)

theorem measure_ok {z : Codec} {f : Vec} {i l n : Nat} {t a : Mem}
    (hf : Row f z.B z.F) (hi : i < z.Q)
    (ht : Agrees (entries z.w z.page) t (table z.w z.page))
    (ha : Agrees (z.h+3) a (stream z.w z.page (z.spot f)))
    (hl : l = rank f (z.row i)) (hn : n = rank f (z.tail i)-l) (hu : n < z.w) :
    z.measure t a i l n = rank f i := by
  obtain ⟨h₁,h₂,h₃,_,_⟩ := cuts hi
  have hv := rank_mono f _ _ h₁
  have hx := rank_mono f _ _ h₂
  have hy := rank_mono f _ _ h₃
  have hs : (l+1)/z.w + 1 < z.h+3 := hl.symm ▸ stream_room hf (z.row i)
  rw [measure, runCount_eq (z.spot_lt f) ht ha hs hu (Nat.mod_lt _ z.pp)]
  have he : (total n fun j => bit (decide (z.spot f (l+1+j) ≤ i%z.page))) =
      total n (fun j => bit (decide (j < rank f i - l))) := by
    apply total_congr; intro j hj
    have := test (f := f) (u := l+1+j) hi (by omega) (by omega)
    exact congrArg bit (decide_eq_decide.mpr (by omega))
  rw [he,initial (by omega)]
  omega

theorem retrieve {z : Codec} {f : Vec} {i : Nat} (hf : Row f z.B z.F)
    (hi : i < z.Q) (h : rank f (z.start i) < rank f i) :
    (f (z.start i) + z.extra f (rank f i), z.start i + z.spot f (rank f i)) =
      (f i,threshold z.Q f (f i)) := by
  have hj := (cuts hi).2.2.1
  have ht := id_range hi h (rank_mono f i _ hj)
  have hp : z.start i + z.spot f (rank f i) = z.idAt f (rank f i) := by
    rw [← ht.2.2]; exact Nat.div_add_mod' _ _
  have hq : z.idAt f (rank f i) = threshold z.Q f (f i) := hf.first i _
  have hs : f (z.idAt f (rank f i)) = f i := hf.same hi
  have hh := hf.mono _ _ (Nat.le_of_lt ht.1)
  dsimp only [extra]
  rw [hp,ht.2.2, Nat.add_sub_of_le hh,hs,hq]

end Codec

end RangeMode.Rise
