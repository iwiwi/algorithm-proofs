module

public import RangeMode.FineBuild

@[expose] public section

namespace RangeMode.Fine
open RAM Machine Machine.Cmd Fringe Concrete

def inspect :=
  cond (W (R 7 + K 2*R 6)) (R 14) skip
    (cond (R 11) (W (R 7+R 14)) skip
      (set 12 (W (W (R 7+R 14))) ;;ₘ set 13 (R 14+K 1)))
def seek :=
  set 12 (K 0) ;;ₘ set 13 (K 0) ;;ₘ set 14 (K 0) ;;ₘ
  loop (R 14) (K 2*R 6) (inspect ;;ₘ set 14 (R 14+K 1))

variable {A : List Nat} {s p B j f : Nat} {m r : Tape}

theorem probe (hr : Ready A s p B m) (hm : Positions.Correct A (occ A.length m))
    (hb : p+2*B≤12*A.length) (hl : j≤A.length) (hf : f<2*B)
    (h6 : r 6=B) (h7 : r 7=p) (h11 : r 11=j) (h14 : r 14=f) :
    ∃ u, Keep 12 r u ∧ u 14=f ∧
      (if f<peak A s j then u 13=f+1 ∧ f+1≤freq A s j (u 12) else u=r) ∧
      Exec (cap A.length) inspect r m u m 4 := by
  have ht := hr.last
  have hx := peak_mono A s hl
  by_cases he : peak A s A.length≤f
  · exact ⟨r,Keep.self _ _,h14,by rw [ite_eq_right (by omega)],
      (takeYes (by unfold cap; msimp <;> omega) .skip).le (by decide)⟩
  have hp := hr.filled f hf (by omega)
  have h₁ : LTtest (cap A.length) r m (R 14) (W (R 7+K 2*R 6)) := by
    unfold cap; msimp <;> omega
  by_cases h : f<peak A s j
  · have hj := hp.test.mpr h
    have hn := Nat.lt_of_lt_of_le hj hl
    have hu : m (m (p+f))=Positions.key A (m (p+f)) := hm.item _ hn
    let x := m (m (p+f))
    refine ⟨put (put r 12 x) 13 (f+1),((Keep.self _ _).edit _ _).edit _ _,h14,?_,
      takeNo h₁ (takeNo ?_ (.seq (assign (z:=x) ?_) (assign ?_)))⟩
    · simp [h,put,x,hu,hp.works hj]
    all_goals unfold cap; try unfold x
    all_goals msimp <;> omega
  have hj := mt hp.test.mp h
  refine ⟨r,Keep.self _ _,h14,by simp [h],(takeNo h₁ (takeYes ?_ .skip)).le (by decide)⟩
  unfold cap; msimp <;> omega

theorem seek_spec (hr : Ready A s p B m) (hm : Positions.Correct A (occ A.length m))
    (hb : p+2*B≤12*A.length) (hl : j≤A.length) (hn : 0<A.length)
    (h6 : r 6=B) (h7 : r 7=p) (h11 : r 11=j) :
    ∃ u, Keep 12 r u ∧ u 13=min (2*B) (peak A s j) ∧
      u 13≤freq A s j (u 12) ∧ Exec (cap A.length) seek r m u m (4+12*B) := by
  let I := fun f (a : Tape) => Keep 12 r a ∧ a 14=f ∧
    a 13=min f (peak A s j) ∧ a 13≤freq A s j (a 12)
  let a := put (put (put r 12 0) 13 0) 14 0
  have hi : I 0 a := ⟨(((Keep.self _ _).edit _ _).edit _ _).edit _ _,by simp [a,put],
    by simp [a,put],by simp [a,put]⟩
  have guard : ∀ f, 0≤f → f≤2*B → ∀ b, I f b →
      Good (cap A.length) b m (R 14) f ∧ Good (cap A.length) b m (K 2*R 6) (2*B) := by
    intro f _ _ b h
    have := (h.1.eq 6).trans h6
    exact ⟨⟨trivial,h.2.1⟩,by unfold cap; msimp <;> omega⟩
  have step : ∀ f, 0≤f → f<2*B → ∀ b, I f b →
      ∃ u, I (f+1) u ∧ Exec (cap A.length) (inspect ;;ₘ set 14 (R 14+K 1)) b m u m 5 := by
    intro f _ hf b h
    obtain ⟨k,e,eq,hs⟩ := h
    obtain ⟨u,ku,hu,hy,eu⟩ := probe hr hm hb hl hf ((k.eq 6).trans h6)
      ((k.eq 7).trans h7) ((k.eq 11).trans h11) e
    refine ⟨put u 14 (f+1),⟨(k.chain ku).edit _ _,by simp [put],?_⟩,eu.seq (assign ?_)⟩
    · simp only [put,show (13:Nat)≠14 by decide,show (12:Nat)≠14 by decide,ite_false]
      split at hy
      · exact ⟨by omega,by omega⟩
      rw [hy]; exact ⟨by omega,hs⟩
    unfold cap; msimp <;> omega
  obtain ⟨u,⟨ku,_,hu,hx⟩,eu⟩ := repeatReg I (Nat.zero_le _) guard step hi
  refine ⟨u,ku,hu,hx,(Exec.seq (assign (z:=0) ?_)
    (.seq (assign (z:=0) ?_) (.seq (assign (z:=0) ?_) eu))).le (by omega)⟩
  all_goals unfold cap; msimp <;> omega

end RangeMode.Fine
