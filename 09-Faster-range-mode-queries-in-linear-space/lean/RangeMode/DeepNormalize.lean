module

public import RangeMode.DeepTower

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

/-- A modular equality mask can have many true lanes. Two canonical
names and the first selected values certify that every match is exact. -/
def atOne (t s : Nat) := Directory.champion (fun i => bit (marked s i)) t
def headVal (t s : Nat) (x : Vec) :=
  let i := atOne t s
  if marked s i then x i+1 else 0

def normal (U t s : Nat) (x : Vec) : Vec := fun i =>
  if marked s i then U+x i-x (atOne t s) else 0

def axis (U t s r : Nat) (X : Book) : Book :=
  fun j => normal U t s (segment t r (X j))

theorem chosen {t s i : Nat} (hi : i < t) (hs : marked s i) : marked s (atOne t s) := by
  have hh : bit (marked s i) ≤ bit (marked s (atOne t s)) :=
    (Directory.champion_spec (Nat.zero_lt_of_lt hi) (fun j => bit (marked s j))).2 _ hi
  cases h : marked s (atOne t s) with
  | true => rfl
  | false => rw [hs,h] at hh; contradiction

def TrueOn (t s c : Nat) (x y : Vec) :=
  ∀ i < t, marked s i → x i+c = y i

def heads (a b c : Nat) := a = 0 ∨ a+c = b

theorem norm_iff {U t : Nat} (ht : 0 < t) {x y : Vec} (hx : ∀ i < t, x i ≤ U) (hy : ∀ i < t, y i ≤ U)
    (s c : Nat) :
    TrueOn t s c x y ↔
      (∀ i < t, normal U t s x i = normal U t s y i) ∧ heads (headVal t s x) (headVal t s y) c := by
  have hp (i : Nat) (hi : i < t) : atOne t s < t :=
    (Directory.champion_spec (Nat.zero_lt_of_lt hi) _).1
  constructor
  · intro h
    constructor
    · intro i hi
      cases hs : marked s i with
      | false => simp [normal,hs]
      | true =>
        have := h _ (hp i hi) (chosen hi hs)
        have := h i hi hs
        rw [normal,normal,ite_eq_left hs,ite_eq_left hs]; omega
    · dsimp only [heads,headVal]
      split
      · rename_i he
        have := h _ (hp 0 ht) he; omega
      · omega
  · rintro ⟨hn,hh⟩ i hi hs
    have he := hn i hi
    rw [normal,normal,ite_eq_left hs,ite_eq_left hs] at he
    have hj := chosen hi hs
    have := hx _ (hp i hi)
    have := hy _ (hp i hi)
    simp only [heads,headVal,hj,ite_true] at hh
    omega

namespace Sim

def certSize (p : Sim) := p.A*(2^p.t*(p.G*2))

def cert (p : Sim) (X : Book) : Mem :=
  pack (2^p.t*(p.G*2)) fun r =>
    pack (p.G*2) fun s =>
      let Y := axis (2^p.l) p.t s r X
      pack 2 fun i a => if a = 0 then name p.G p.t Y (Y i)
        else headVal p.t s (segment p.t r (X i))

def certAt (p : Sim) (m : Mem) (r s i : Nat) :=
  view (view (view m (r*(2^p.t*(p.G*2)))) (s*(p.G*2))) (i*2)

def clean (p : Sim) (m : Mem) (r s i j c : Nat) :=
  let a := p.certAt m r s i
  let b := p.certAt m r s j
  decide (a 0 = b 0 ∧ ((a 1).toNat = 0 ∨ (a 1).toNat+c = (b 1).toNat))

theorem clean_iff {p : Sim} {X : Book} {m : Mem}
    (hx : ∀ a < p.G, Bounded p.D p.l (X a)) (hm : Agrees p.certSize m (p.cert X))
    {r s i j : Nat} (hr : r < p.A) (hs : s < 2^p.t)
    (hi : i < p.G) (hj : j < p.G) (c : Nat) :
    p.clean m r s i j c ↔ TrueOn p.t s c (segment p.t r (X i)) (segment p.t r (X j)) := by
  let Y := axis (2^p.l) p.t s r X
  have hu := pack_at (pack_at hm hr) hs
  have ha := pack_at hu hi
  have hb := pack_at hu hj
  have he : p.clean m r s i j c ↔
      name p.G p.t Y (Y i) = name p.G p.t Y (Y j) ∧
      heads (headVal p.t s (segment p.t r (X i))) (headVal p.t s (segment p.t r (X j))) c := by
    simp only [clean,certAt,decide_eq_true_eq,ha 0 (by decide),ha 1 (by decide),
      hb 0 (by decide),hb 1 (by decide),ite_true,ite_eq_right (by decide : ¬(1:Nat) = 0),
      Int.toNat_natCast,Int.ofNat_inj,heads]
    rfl
  have hbnd {a : Nat} (ha : a < p.G) (u : Nat) (hu : u < p.t) :
      segment p.t r (X a) u ≤ 2^p.l := Nat.le_of_lt (hx a ha _ (pair_lt hr hu))
  rw [he,norm_iff p.ht (hbnd hi) (hbnd hj)]
  apply and_congr_left; intro _
  constructor
  · intro h a ha'
    have hc := name_spec hi p.t Y a ha'
    rw [h] at hc
    exact hc.symm.trans (name_spec hj p.t Y a ha')
  · intro h; exact name_congr h _ Y

end Sim

end RangeMode.Deep
