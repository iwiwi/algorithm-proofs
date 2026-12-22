module

public import RangeMode.CrossFind

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Grid
open Fringe

def restore (p : Grid) (m : Mem) (a : Positions.Access) (n i j f : Nat) : Work Best :=
  let c := p.dest m true f (j/p.s.w)
  let k := p.dest m false f (i/p.s.w+1)
  let b := if f = 0 then (⟨⟨0,0⟩,1⟩ : Work Best)
    else if i < c then front a n ((c-1)*p.s.B) (c*p.s.B) (p.s.lo j*p.s.B) ⟨0,f-1⟩
    else back a n (p.s.hi i*p.s.B) ((k-1)*p.s.B) (k*p.s.B) ⟨0,f-1⟩
  ⟨b.val,512+b.time⟩

def Witness (s : Spec) (A : List Nat) (i j f : Nat) (b : Work Best) :=
  Fits (s.valAt A i j) b.val ∧ b.val.freq = f ∧ b.time ≤ 580+84*s.B

theorem lift_ok {s : Spec} {A : List Nat} {i j u v f : Nat} {b : Work Best}
    (hl : i ≤ u) (hm : u ≤ v) (hr : v ≤ j)
    (h : Opt A (u*s.B) (v*s.B) b.val) (hf : s.top A u v = f)
    (ht : b.time ≤ 68+84*s.B) :
    Witness s A i j f ⟨b.val,512+b.time⟩ := by
  have ha := freq_add A b.val.key (Nat.mul_le_mul_right s.B hl) (Nat.mul_le_mul_right s.B hm)
  have hb := freq_add A b.val.key (Nat.mul_le_mul_right s.B (Nat.le_trans hl hm))
      (Nat.mul_le_mul_right s.B hr)
  refine ⟨?_,Eq.trans h.2 hf,by dsimp; omega⟩
  have hx : b.val.freq ≤ freq A (u*s.B) (v*s.B) b.val.key := h.1
  simp only [Fits,Spec.valAt]; omega

theorem recover_prefix {p : Grid} {A : List Nat} {a : Positions.Access}
    {i j f : Nat} (ha : Positions.Correct A a) (hj : j < p.Q)
    (hle : j*p.s.B ≤ A.length) (hf : f = p.s.side A i j) (hp : 0 < f)
    (hs : i < p.destination A true f (j/p.s.w)) :
    let c := p.destination A true f (j/p.s.w)
    let b := front a A.length ((c-1)*p.s.B) (c*p.s.B) (p.s.lo j*p.s.B) ⟨0,f-1⟩
    Witness p.s A i j f ⟨b.val,512+b.time⟩ := by
  let c := p.destination A true f (j/p.s.w)
  let v := p.s.lo j
  have hv : v ≤ j := (p.s.cuts j).1
  have he : p.s.top A v v = 0 := empty_peak A (Nat.le_refl _)
  have hr : c ≤ v := by
    have he' : v < c ↔ f ≤ p.s.top A v v := last_ok (Nat.lt_of_le_of_lt hv hj)
    omega
  have hc : c < p.Q := Nat.lt_of_le_of_lt (Nat.le_trans hr hv) hj
  have hs' : c < c ↔ f ≤ p.s.top A c v := last_ok hc
  have hi' : i < c := hs
  have hu : c-1 < c := by omega
  have hn : c-1 < c ↔ f ≤ p.s.top A (c-1) v := last_ok (Nat.lt_trans hu hc)
  have hul : i ≤ c-1 := by omega
  have hh : p.s.top A (c-1) v ≤ p.s.top A i v :=
    Contour.peak_left A (Nat.mul_le_mul_right _ hul) _
  have hh' : p.s.top A i v ≤ f := hf.symm ▸ Nat.le_max_right _ _
  have ht : p.s.top A (c-1) v = f := by omega
  have hk := recover_left ha (Nat.mul_le_mul_right _ (Nat.le_of_lt hu))
    (Nat.mul_le_mul_right _ hr) (Nat.le_trans (Nat.mul_le_mul_right _ hv) hle)
    ht (show p.s.top A c v < f by omega)
  refine lift_ok hul (by omega : c-1 ≤ v) hv hk.1 ht ?_
  have := hk.2
  rw [← Nat.sub_mul,show c-(c-1) = 1 by omega, Nat.one_mul] at this
  exact this

theorem recover_suffix {p : Grid} {A : List Nat} {a : Positions.Access}
    {i j f : Nat} (ha : Positions.Correct A a) (hj : j < p.Q)
    (hle : j*p.s.B ≤ A.length) (hp : 0 < f)
    (hs : p.s.top A (p.s.hi i) j = f) :
    let k := p.destination A false f (i/p.s.w+1)
    let b := back a A.length (p.s.hi i*p.s.B) ((k-1)*p.s.B) (k*p.s.B) ⟨0,f-1⟩
    Witness p.s A i j f ⟨b.val,512+b.time⟩ := by
  let k := p.destination A false f (i/p.s.w+1)
  let u := p.s.hi i
  have hu : i < u := (p.s.cuts i).2
  have hj' : k ≤ j ↔ f ≤ p.s.top A u j := first_ok hj
  have hr : k ≤ j := hj'.mpr (Nat.le_of_eq hs.symm)
  have hk : k < p.Q := Nat.lt_of_le_of_lt hr hj
  have hn : k ≤ k ↔ f ≤ p.s.top A u k := first_ok hk
  have he : u < k := by
    apply Nat.lt_of_not_ge
    intro h
    have he' : p.s.top A u k = 0 := empty_peak A (Nat.mul_le_mul_right _ (by omega))
    omega
  have hx : k-1 < k := by omega
  have hq : k ≤ k-1 ↔ f ≤ p.s.top A u (k-1) := first_ok (Nat.lt_trans hx hk)
  have hh : p.s.top A u k ≤ p.s.top A u j := peak_mono A _ (Nat.mul_le_mul_right _ hr)
  have ht : p.s.top A u k = f := by change p.s.top A u j = f at hs; omega
  have hv := recover ha (Nat.mul_le_mul_right _ (show u ≤ k-1 by omega))
    (Nat.mul_le_mul_right _ (Nat.le_of_lt hx)) (Nat.le_trans (Nat.mul_le_mul_right _ hr) hle)
    ht (show p.s.top A u (k-1) < f by omega)
  refine lift_ok (Nat.le_of_lt hu) (Nat.le_of_lt he) hr hv.1 ht ?_
  have := hv.2
  rw [← Nat.sub_mul,show k-(k-1) = 1 by omega, Nat.one_mul] at this
  exact this

theorem restore_ok {p : Grid} {A : List Nat} {m : Mem} {a : Positions.Access}
    {i j f : Nat} (hm : Agrees p.cells m (p.memory A)) (ha : Positions.Correct A a)
    (hi : i < p.Q) (hj : j < p.Q) (hle : j*p.s.B ≤ A.length)
    (hf : f = p.s.side A i j) (hu : f ≤ p.F) :
    Witness p.s A i j f (p.restore m a A.length i j f) := by
  simp only [restore]
  split
  · rename_i h
    exact ⟨Nat.zero_le _,h.symm,by dsimp; omega⟩
  rename_i h
  have hp : 0 < f := by omega
  rw [dest_ok hm (group_lt hj) hp hu]
  split
  · rename_i he
    exact recover_prefix ha hj hle hf hp he
  · rename_i he
    have hx := last_ok (f := f) (g := j/p.s.w) (A := A) hi
    have h' : p.s.top A (p.s.hi i) j = f := by
      unfold Spec.side Spec.lo at hf
      omega
    have hl : p.s.hi i < j := by
      apply Nat.lt_of_not_ge
      intro hh
      have hv : p.s.top A (p.s.hi i) j = 0 := empty_peak A (Nat.mul_le_mul_right _ hh)
      omega
    have hg : i/p.s.w+1 < p.groups := Nat.lt_of_mul_lt_mul_right
      (show (i/p.s.w+1)*p.s.w < p.groups*p.s.w from Nat.lt_trans hl hj)
    rw [dest_ok hm hg hp hu]
    exact recover_suffix ha hj hle hp h'

end Grid

end RangeMode.Cross
