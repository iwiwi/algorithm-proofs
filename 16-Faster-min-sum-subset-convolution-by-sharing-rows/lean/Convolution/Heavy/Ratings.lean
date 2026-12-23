module

public import Convolution.Heavy.Sample

@[expose] public section
set_option autoImplicit false

/-! A row may contain a large number of tied minima. A rating uses just
one prime for each occurrence, testing the three adjacent residues.
Coincidences at a small prime may count more than once. -/

namespace MSSC.Heavy

def vote (a b : Int) (p : Nat) := hit (a%(p:Int) = b%(p:Int))

def points (a b : Int) (p : Nat) :=
  vote a (b-1) p + vote a b p + vote a (b+1) p

def good (m a : Int) : Bool := decide (a=m ∨ a=m+1)
def close (m b : Int) := m-1 ≤ b ∧ b ≤ m+2

variable {A : Type} {v : A → Int} {l : List A} {w p : Nat} {m a b : Int}

def rating (w : Nat) (l : List A) (v : A → Int) (b : Int) :=
  mass (sample w l) fun z => points (v z.1) b z.2

def losses (l : List A) (v : A → Int) (m : Int) :=
  mass l fun x => hit (good m (v x) = false)

def pass (w : Nat) (l : List A) (v : A → Int) (x : A) :=
  decide (l.length ≤ 2 * rating w l v (v x))

theorem good_iff : good m a ↔ a=m ∨ a=m+1 := by simp [good]

theorem vote_bound (a b : Int) (p : Nat) : vote a b p ≤ 1 := by unfold vote hit; split <;> decide

theorem points_bound (a b : Int) (p : Nat) : points a b p ≤ 3 :=
  Nat.add_le_add (Nat.add_le_add (vote_bound ..) (vote_bound ..)) (vote_bound ..)

theorem agree (ha : good m a) (hb : good m b) (p : Nat) : 1 ≤ points a b p := by
  have h : a=b-1 ∨ a=b ∨ a=b+1 := by rw [good_iff] at ha hb; omega
  rcases h with e|e|e
  · have : vote a (b-1) p = 1 := by simp [vote,e]
    unfold points; omega
  · have : vote a b p = 1 := by simp [vote,e]
    unfold points; omega
  · have : vote a (b+1) p = 1 := by simp [vote,e]
    unfold points; omega

theorem lower (hb : good m b) (w : Nat) (l : List A) (v : A → Int) :
    l.length ≤ rating w l v b + losses l v m := by
  unfold rating losses
  rw [← sample_mass w l,← mass_add]
  have e : l.length = mass (sample w l) (fun _ => 1) := by simp [mass_const,sample_length]
  rw [e]
  apply mass_le
  intro z _
  by_cases h : good m (v z.1)
  · exact Nat.le_trans (agree h hb _) (Nat.le_add_right ..)
  · simp [show good m (v z.1) = false from Bool.eq_false_iff.mpr h]

theorem rare (hne : a ≠ b) (he : (a-b).natAbs ≤ 2^(w+5)) :
    mass (keys w) (vote a b) ≤ w+5 := by
  change mass (keys w) (fun p => hit (a%(p:Int)=b%(p:Int))) ≤ _
  rw [← length_by_decide]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply Nat.le_trans _ he
  apply factor_bound ((nodup _).filter _) (fun _ h => prime (List.mem_filter.mp h).1) _
    (Int.natAbs_pos.mpr (by omega))
  intro p hp
  have h := of_decide_eq_true (List.mem_filter.mp hp).2
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
    (Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)))

theorem few (h : ¬ close m b) (hm : m.natAbs ≤ 2^(w+2)) (hb : b.natAbs ≤ 2^(w+2)) :
    mass (keys w) (fun p => points m b p + points (m+1) b p) ≤ 6*(w+5) := by
  have aux (x y : Int) (hx : x=m ∨ x=m+1) (hy : y=b-1 ∨ y=b ∨ y=b+1) :
      mass (keys w) (vote x y) ≤ w+5 := by
    apply rare (by unfold close at h; omega)
    have := Nat.two_pow_pos (w+2)
    rw [show w+5=w+2+3 by omega,Nat.pow_add,show 2^3=8 from rfl]
    omega
  have := aux m (b-1) (Or.inl rfl) (Or.inl rfl)
  have := aux m b (Or.inl rfl) (Or.inr (Or.inl rfl))
  have := aux m (b+1) (Or.inl rfl) (Or.inr (Or.inr rfl))
  have := aux (m+1) (b-1) (Or.inr rfl) (Or.inl rfl)
  have := aux (m+1) b (Or.inr rfl) (Or.inr (Or.inl rfl))
  have := aux (m+1) (b+1) (Or.inr rfl) (Or.inr (Or.inr rfl))
  simp only [points,mass_add]
  omega

theorem upper (h : ¬ close m b) (hm : m.natAbs ≤ 2^(w+2)) (hb : b.natAbs ≤ 2^(w+2))
    (l : List A) (v : A → Int) :
    rating w l v b ≤ cycles w l.length * (w+5) * 6 + 3*losses l v m := by
  let f p := points m b p + points (m+1) b p
  have e : mass (sample w l) (fun z => f z.2) ≤ cycles w l.length * (w+5) * 6 := by
    have := Nat.le_trans (sample_upper w l f) (Nat.mul_le_mul_left _ (few h hm hb))
    exact Nat.le_trans this (Nat.le_of_eq (by ac_rfl))
  apply Nat.le_trans _ (Nat.add_le_add_right e _)
  unfold losses
  rw [← sample_mass w l,← mass_mul_left,← mass_add]
  apply mass_le
  intro z _
  by_cases a : good m (v z.1)
  · unfold f
    rcases good_iff.mp a with g|g <;> rw [g] <;> omega
  · have hz : good m (v z.1) = false := Bool.eq_false_iff.mpr a
    rw [hit_yes hz]
    exact Nat.le_trans (points_bound ..) (Nat.le_add_left ..)

end MSSC.Heavy
