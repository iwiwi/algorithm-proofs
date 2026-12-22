module

public import RangeMode.SweepColor

@[expose] public section

namespace RangeMode.Sweep
open Probe Packed Thin Digits Deep Fringe Ladder

theorem fourth {d l t r c : Nat} {x y : Vec}
    (h : Register l t) (he : t = 2^r) (hr : 4*r+4 ≤ t)
    (hx : Deep.Bounded d l x) (hy : Deep.Bounded d l y) (hc : c < 2^l) :
    t^4*load d c x y (modAt (2*t) d c x y) ≤ d := by
  obtain ⟨k,K,hk,hK,ht⟩ := h
  have hv := sparse (t := 2*t) hk hK hx hy hc
  have h0 : 0 < K := by
    have ha := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (Run.constant_pos hk))
      (Nat.pow_pos (by decide))) hK
    by_cases hz : K = 0
    · rw [hz,Nat.zero_pow hk] at ha; omega
    · omega
  have hs : t^4*K ≤ startMod (2*t) := by
    have hq : t*t ≤ 2^t := by
      conv => lhs; rw [he,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hb := Nat.mul_le_mul hq ht
    rw [startMod,← Nat.pow_add,show t+(t-1)=2*t-1 by omega] at hb
    conv => lhs; rw [show t^4=t*t*(t*t) by rw [show (4:Nat)=2+2 by decide,Nat.pow_add,Nat.pow_two],Nat.mul_assoc (t*t)]
    exact hb
  apply Nat.le_of_mul_le_mul_right _ h0
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hs) hv

namespace Screen

def falseHits (s : Screen) (P : Prefixes) (g h c : Nat) : Mask :=
  fun k => spurious (s.a.b.quotient P g k) (s.a.b.quotient P h k) c (s.modulus P g h c)

theorem mod_bound {s : Screen} {P : Prefixes} {c : Nat} (hp : s.a.b.Monotone P)
    (hc : c < 2^s.a.b.p.l) (g h : Nat) :
    weight s.a.b.p.D (s.falseHits P g h c) ≤ s.B := by
  have hb (g : Nat) : Deep.Bounded s.a.b.p.D s.a.b.p.l (s.a.b.quotient P g) :=
    fun k hk => Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hp.bound k hk _)
  have he : s.t^4*weight s.a.b.p.D (s.falseHits P g h c) ≤ s.a.b.p.D :=
    fourth s.reg s.eq s.large_t (hb g) (hb h) hc
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos s.tp : 0 < s.t^4)
  apply Nat.le_trans he
  rw [Nat.mul_comm]; exact s.quartic

theorem partition {s : Screen} {P : Prefixes} {i z g h k : Nat}
    (hi : i < s.rounds) (hz : z < 4) (S : Mask)
    (hs : (s.input P g h (s.a.cut P g h z) S).keep (i+1) k) :
    let c := s.a.cut P g h z
    (s.a.free P g k && (s.a.graph P).edge g h k) = true ∨
    s.falseHits P g h c k = true ∨ s.collisions P g h c i k = true := by
  intro c
  have he : s.X P g h c i k = s.Y P g h c i k := Sift.Inputs.last hs
  have hf : s.a.free P g k = true := by
    cases ht : s.a.free P g k with
    | true => rfl
    | false =>
      dsimp only [X,left] at he
      rw [ite_eq_right (by simp [ht])] at he
      have hh : s.Y P g h c i k < 2^(s.len i) := hash_bound (s.len_le i hi) _ _
      omega
  by_cases ha : s.a.b.quotient P g k + c = s.a.b.quotient P h k
  · exact Or.inl (Bool.and_eq_true_iff.mpr ⟨hf,(s.a.edge_iff ..).mpr ⟨z,hz,ha⟩⟩)
  right
  let m := s.modulus P g h c
  by_cases hv : s.label P g m (c%m) k = s.label P h m 0 k
  · rw [label,label,Nat.add_zero,Nat.mod_mod,← Nat.add_mod] at hv
    exact Or.inl (decide_eq_true ⟨hv,ha⟩)
  right
  dsimp only [X,left] at he
  rw [ite_eq_left hf] at he
  exact decide_eq_true ⟨hv,he⟩

theorem survivors {s : Screen} {P : Prefixes} {i z g h : Nat}
    (hp : s.a.b.Monotone P) (hi : i < s.rounds) (hz : z < 4)
    (hgood : s.a.escape P g h ≤ s.B) (S : Mask) :
    let c := s.a.cut P g h z
    weight s.U ((s.input P g h c S).keep (i+1)) ≤ 8*s.B := by
  intro c
  have hc : c < 2^s.a.b.p.l :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Frame.center_lt hp s.a.dp g h)
  have hm := mod_bound (s := s) hp hc g h
  have he : weight s.U ((s.input P g h c S).keep (i+1)) ≤
      s.a.escape P g h + weight s.a.b.p.D (s.falseHits P g h c) +
        weight s.U (s.collisions P g h c i) := by
    apply Nat.le_trans _ (Nat.add_le_add_right (Nat.add_le_add
      (weight_mono (fun k => s.a.free P g k && (s.a.graph P).edge g h k) s.Ul)
      (weight_mono (s.falseHits P g h c) s.Ul)) _)
    rw [weight,weight,weight,weight,← total_add,← total_add]
    apply total_le; intro k _
    cases hx : (s.input P g h c S).keep (i+1) k with
    | false => exact Nat.zero_le _
    | true =>
      rcases partition hi hz S hx with h₁ | h₂ | h₃
      · rw [h₁]; omega
      · rw [h₂]; omega
      · rw [h₃]; omega
  have := s.collision_bound P hi g h c
  omega

end Screen

end RangeMode.Sweep
