module

public import RangeMode.DeepNormalize
public import RangeMode.RunCorrect

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

def spurious (x y c m : Nat) := decide ((x+c)%m = y%m ∧ x+c ≠ y)

def load (d c : Nat) (x y : Vec) (m : Nat) :=
  total d (fun i => bit (spurious (x i) (y i) c m))

def startMod (t : Nat) := 2^(t-1)
def modAt (t d c : Nat) (x y : Vec) :=
  Run.step (load d c x y) (startMod t) 1

theorem mod_range {t : Nat} (ht : 0 < t) (d c : Nat) (x y : Vec) :
    0 < modAt t d c x y ∧ modAt t d c x y < 2^t := by
  have hp : 0 < startMod t := Nat.pow_pos (by decide)
  have hu : 2*startMod t = 2^t := by
    rw [startMod,← Nat.pow_succ',show (t-1).succ = t by omega]
  have hh := Run.step_range (load d c x y) hp 1
  unfold modAt; omega

def Register (l t : Nat) :=
  ∃ k K : Nat, 0 < k ∧ Run.constant k ^ (2^k) * 2^(l+1) ≤ K^k ∧ t*t*K ≤ startMod t

theorem sparse {d l t c k K : Nat} {x y : Vec} (hk : 0 < k)
    (hK : Run.constant k ^ (2^k) * 2^(l+1) ≤ K^k)
    (hx : Bounded d l x) (hy : Bounded d l y) (hc : c < 2^l) :
    startMod t * load d c x y (modAt t d c x y) ≤ d*K := by
  have hp : 0 < startMod t := Nat.pow_pos (by decide)
  have hh (i : Nat) (hi : i < d) :
      total (startMod t) (fun a => bit (spurious (x i) (y i) c (startMod t+a))) ≤ K := by
    by_cases he : x i+c = y i
    · simp [spurious,he,bit,total_const]
    let v := ((x i : Int)+c-y i).natAbs
    have lo : 0 < v := by unfold v; omega
    have up : v ≤ 2^(l+1) := by
      have := hx i hi; have := hy i hi
      rw [Nat.pow_succ]; unfold v; omega
    have hd := Run.one_divisor (m := 1) (h := startMod t) hk lo
      (Nat.le_trans (Nat.mul_le_mul_left _ up) hK)
    simp only [Nat.one_mul,Nat.one_dvd,decide_true,show bit true = 1 from rfl,Nat.mul_one] at hd
    apply Nat.le_trans _ hd
    apply count_le; intro a _ hh
    simp only [spurious,decide_eq_true_eq] at hh
    exact decide_eq_true (Int.ofNat_dvd_left.mp ((Run.residue_eq (x i) c (y i) (startMod t+a)).mp
      (by rw [← Nat.add_mod]; exact hh.1)))
  have hv : startMod t * load d c x y (modAt t d c x y) ≤ d*K := by
    apply Nat.le_trans (m := total (startMod t) (fun z => load d c x y (startMod t+z)))
    · rw [← total_const]
      apply total_le
      intro z hz
      simpa only [modAt,Nat.one_mul] using Run.step_min (load d c x y) hp 1 z hz
    · unfold load; rw [total_flip]; exact total_bound hh
  exact hv

theorem progress {d l t c : Nat} {x y : Vec}
    (h : Register l t) (hx : Bounded d l x) (hy : Bounded d l y) (hc : c < 2^l) :
    t*t*load d c x y (modAt t d c x y) ≤ d := by
  obtain ⟨k,K,hk,hK,ht⟩ := h
  have hv := sparse (t := t) hk hK hx hy hc
  have h0 : 0 < K := by
    have ha := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (Run.constant_pos hk))
      (Nat.pow_pos (by decide))) hK
    by_cases he : K = 0
    · rw [he,Nat.zero_pow hk] at ha; omega
    · omega
  apply Nat.le_of_mul_le_mul_right _ h0
  rw [Nat.mul_right_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ ht) hv

/-- The first reduction in the perfect dictionary always succeeds
under the same divisor condition used for the online corrections. -/
theorem cheap {l t : Nat} {f : Vec} (ht : 0 < t) (h : Register l t)
    (hf : Bounded (neighbors t) l f) :
    cap l (addrBits t) (modulus (addrBits t) (neighbors t) f) = 2*addrBits t := by
  let w := addrBits t
  let r := neighbors t
  have hr : 0 < r := Nat.pow_pos (by decide)
  obtain ⟨k,K,hk,hK,hu⟩ := h
  have hh : K ≤ 2^t := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos ht ht))
    (Nat.le_trans hu (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  have hl : r*r*K < startMod (2*w) := by
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hh)
    unfold r w neighbors addrBits startMod
    rw [← Nat.pow_add,← Nat.pow_add]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
  have hs := sparse (x := rows r f) (y := cols r f) (t := 2*w) (d := r*r) hk hK
    (fun _ hd => hf _ ((Nat.div_lt_iff_lt_mul hr).mpr hd))
    (fun _ _ => hf _ (Nat.mod_lt _ hr)) (by exact Nat.pow_pos (by decide) : 0 < 2^l)
  have eq : load (r*r) 0 (rows r f) (cols r f) = residueClash r f := by
    funext q; simp only [load,residueClash,spurious,Nat.add_zero]
  rw [modAt,eq] at hs
  have he : residueClash r f (trial w r f) = 0 := by
    by_cases he : 0 < residueClash r f (trial w r f)
    · have hz := Nat.le_mul_of_pos_right (startMod (2*w)) he
      exact False.elim (Nat.not_le_of_lt hl (Nat.le_trans hz hs))
    · omega
  have hp : 0 < half w := Nat.pow_pos (by decide)
  have ht' : 0 < trial w r f := Nat.lt_of_lt_of_le hp (Run.step_range _ hp _).1
  change cap l w (modulus w r f) = 2*w
  simp [modulus,he,cap,Nat.ne_of_gt ht']

def shifted (m u : Nat) (X : Book) : Book := fun i k => (X i k%m+u)%m
def right (m : Nat) (X : Book) : Book := fun i k => X i k%m

namespace Sim

def matchSpace (p : Sim) := 2^p.t*(2^p.t*p.space (stages p.t))

def data (p : Sim) (X : Book) : Mem :=
  pack (2^p.t*p.space (stages p.t)) fun m =>
    pack (p.space (stages p.t)) fun u =>
      p.image (shifted m u X) (right m X) (stages p.t)

def lookup (p : Sim) (img : Mem) (i j c m : Nat) :=
  let w := p.space (stages p.t)
  let a := view img (m*(2^p.t*w))
  p.matchAll i j (stages p.t) (view a (c%m*w))

def Modular (p : Sim) (x y S : Vec) (c m : Nat) :=
  ∀ r < p.A, ∀ a < p.t, marked (S r) a =
    decide ((x (pair p.t r a)+c)%m = y (pair p.t r a)%m)

theorem lookup_spec {p : Sim} {r m i j : Nat} {X : Book} {img : Mem}
    (he : p.t = 2^r) (hl : 0 < m) (hu : m < 2^p.t)
    (hm : Agrees p.matchSpace img (p.data X)) (hi : i < p.G) (hj : j < p.G) (c : Nat) :
    let u := p.lookup img i j c m
    (∀ k < p.A, u.val k < 2^p.t) ∧ p.Modular (X i) (X j) u.val c m ∧
      u.time ≤ p.time (stages p.t) := by
  have hx : p.Fits (shifted m (c%m) X) :=
    fun _ _ _ _ => Nat.lt_trans (Nat.mod_lt _ hl) hu
  have hy : p.Fits (right m X) :=
    fun _ _ _ _ => Nat.lt_trans (Nat.mod_lt _ hl) hu
  have hv := pack_at (pack_at hm hu) (Nat.lt_trans (Nat.mod_lt c hl) hu)
  obtain ⟨hb,hs,ht⟩ := match_ok (stages_safe he) (stages_head _) hx hy hv hi hj
  refine ⟨hb,?_,ht⟩
  intro k hk a ha
  simpa only [lookup,shifted,← Nat.add_mod,right] using hs k hk a ha

end Sim

end RangeMode.Deep
