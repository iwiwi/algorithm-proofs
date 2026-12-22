module

public import RangeMode.CrossRate

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

structure Point where
  id : Nat
  key : Nat
  rank : Nat
  hot : Bool

abbrev Strip := Nat → Point

structure Tag where
  id : Nat
  value : Nat
  hot : Bool

def rare (x y : Point) := decide (x.id = y.id) && (x.hot || y.hot)
def readout (x y : Point) : Fringe.Best :=
  ⟨x.key,if x.id = y.id then y.rank-x.rank else 0⟩

namespace Spec

def tag (s : Spec) (z : Nat) (x : Point) : Tag :=
  ⟨s.code z x.id,s.code z x.rank,x.hot⟩

def possible (s : Spec) (z h : Nat) (a b : Tag) (d : Nat) :=
  if likely s.R a.value b.value h (s.code z d) then d else 0

def predict (s : Spec) (z h : Nat) (a b : Tag) :=
  let f := s.possible z h a b
  if a.id = b.id then
    if a.hot || b.hot then s.U+1 else f (Directory.champion f (s.U+1))
  else 0

def guess (s : Spec) (z t : Nat) (x y : Point) :=
  s.predict z (s.code z t) (s.tag z x) (s.tag z y)

/-- A deterministic count, independent of the lookup's tie breaking. -/
def risk (s : Spec) (z t : Nat) (x y : Point) :=
  bit (clash s.C s.R z x.id y.id) +
    total (s.U+1) (fun f => bit (clash s.C s.R z (x.rank+t+f) y.rank))

theorem estimate {s : Spec} {x y : Point} {z t : Nat}
    (cap : ¬(x.hot || y.hot) → (readout x y).freq ≤ t+s.U)
    (h : t < (readout x y).freq) :
    s.U < s.guess z t x y ∨ (readout x y).freq ≤ t+s.guess z t x y := by
  by_cases he : x.id = y.id
  · have hy : (readout x y).freq = y.rank-x.rank := by simp [readout,he]
    simp only [guess,predict,tag,he,ite_true]
    split
    · exact Or.inl (Nat.lt_succ_self _)
    · rename_i hc
      have := cap hc
      right
      let d := y.rank-x.rank-t
      by_cases hd : d ≤ s.U
      · have hw : x.rank+t+d = y.rank := by unfold d; omega
        have ha := composed s.hc s.R z x.rank t d
        rw [hw] at ha
        let f := s.possible z (s.code z t) (s.tag z x) (s.tag z y)
        have hb : f d = d := by
          simp only [f,possible,tag,code,ha,ite_true]
        have hh := (Directory.champion_spec (Nat.zero_lt_succ s.U) f).2 d (Nat.lt_succ_of_le hd)
        rw [hb] at hh
        change (readout x y).freq ≤ t+f (Directory.champion f (s.U+1))
        change y.rank-x.rank-t ≤ f (Directory.champion f (s.U+1)) at hh
        omega
      · omega
  · simp [readout,he] at h

theorem charged_pair {s : Spec} {x y : Point} {z t : Nat} (h : 0 < s.guess z t x y)
    (fail : s.U < s.guess z t x y ∨ x.id ≠ y.id ∨ y.rank ≠ x.rank+t+s.guess z t x y) :
    1 ≤ bit (rare x y) + s.risk z t x y := by
  have hi : s.code z x.id = s.code z y.id := by
    by_cases e : s.code z x.id = s.code z y.id
    · exact e
    · simp [guess,predict,tag,e] at h
  by_cases he : x.id = y.id
  · by_cases hot : x.hot || y.hot
    · rw [bit_eq (show rare x y by simp [rare,he,hot])]; omega
    let f := s.possible z (s.code z t) (s.tag z x) (s.tag z y)
    let p := Directory.champion f (s.U+1)
    have hp : p < s.U+1 := (Directory.champion_spec (Nat.zero_lt_succ _) f).1
    have hb : s.guess z t x y = f p := by
      simp only [guess,predict,tag,hi,ite_true,ite_eq_right hot]; rfl
    rw [hb] at h fail
    have hv : likely s.R (s.code z x.rank) (s.code z y.rank) (s.code z t) (s.code z p) := by
      by_cases e : likely s.R (s.code z x.rank) (s.code z y.rank) (s.code z t) (s.code z p)
      · exact e
      · simp [f,possible,tag,e] at h
    have hd : f p = p := ite_eq_left hv
    have hq := false_clash s.hc hv (by omega : x.rank+t+p ≠ y.rank)
    have hh := one_term hp (fun d => bit (clash s.C s.R z (x.rank+t+d) y.rank))
    rw [bit_eq hq] at hh
    unfold risk; omega
  · have hh := id_clash s.hc hi he
    rw [risk,bit_eq hh]; omega

theorem risk_rate {s : Spec} {x y : Point} {t : Nat}
    (ha : x.id ≤ s.C) (hb : y.id ≤ s.C)
    (hx : x.rank+t+s.U ≤ s.C) (hy : y.rank ≤ s.C) :
    total s.N (fun z => s.risk z t x y) ≤ (s.U+2)*(14*s.C) := by
  simp only [risk,total_add]
  rw [total_flip,Nat.succ_mul (s.U+1),Nat.add_comm]
  apply Nat.add_le_add _ (clash_rate s.hr s.hc ha hb)
  exact total_bound (fun d hd => clash_rate s.hr s.hc (by omega) hy)

end Spec

end RangeMode.Cross
