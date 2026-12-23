module

public import Convolution.Chunks.Moduli

@[expose] public section
set_option autoImplicit false

/-! Refreshing a checkpoint triples the number of possible tags. The
signed carry lies strictly between -2 and 2 before rounding to an integer. -/

namespace MSSC.Chunks

theorem residue {L a b z t c : Int} (h : 0 < L) (hc : near c) :
    L ∣ a+b-(z+t+c) ↔ ∃ e ∈ guards, a%L + b%L = z%L + (t%L + e*L) + c := by
  let d := a%L + b%L - (z%L + t%L + c)
  have hi (v : Int) : 0 ≤ v%L ∧ v%L < L :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h⟩
  have e : (a+b-(z+t+c)) % L = d % L := by
    unfold d
    rw [Int.sub_emod,Int.sub_emod (a%L + b%L),Int.add_emod a b,Int.add_emod (z+t) c,
      Int.add_emod z t,Int.add_emod (z%L+t%L) c]
  rw [Int.dvd_iff_emod_eq_zero,e,← Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨e,he⟩
    rw [Int.mul_comm] at he
    have hn : (-1)*L ≤ e*L ∧ e*L ≤ 1*L := by
      have l : (-2)*L < d ∧ d < 2*L := by
        have := hi a; have := hi b; have := hi z; have := hi t
        unfold near at hc
        unfold d; omega
      by_cases h₁ : e < -1
      · have := Int.mul_le_mul_of_nonneg_right (show e ≤ -2 by omega) (Int.le_of_lt h)
        omega
      by_cases h₂ : 1 < e
      · have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ e by omega) (Int.le_of_lt h)
        omega
      exact ⟨Int.mul_le_mul_of_nonneg_right (by omega) (by omega),
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)⟩
    exact ⟨e,guard_iff.mpr ⟨Int.le_of_mul_le_mul_right hn.1 h,Int.le_of_mul_le_mul_right hn.2 h⟩,
      by unfold d at he; omega⟩
  · rintro ⟨e,_,he⟩
    exact ⟨e,by rw [Int.mul_comm]; unfold d; omega⟩

def compress (n : Nat) (f a : Table) (L : Nat) :=
  support (cube n) (fun s => f s - a s % (L:Int))

def Data.carries (u : Data) (L : Nat) :=
  (cross u.tags guards).map fun p => p.1 % (L:Int) + p.2 * (L:Int)

def save (x : Input) (u : Data) (j L : Nat) : Data :=
  (compress x.n (x.leftAt j) u.a L,compress x.n (x.rightAt j) u.b L,
   compress x.n (x.state j) u.c L,u.carries L)

def refresh (x : Input) (r : Data) (i j w : Nat) :=
  let u := atStart x r i j
  save x u j (u.lock x.n w)

variable {x : Input} {i j w : Nat} {s a b : Mask} {c : Int} {r u : Data}

theorem Short.saved (h : Short u w) (hs : s ∈ cube x.n) (ha : Cut a b s) (hc : near c)
    (j : Nat) : u.matchAt a b s c ↔
      ∃ t ∈ (save x u j (u.lock x.n w)).offsets a b s 0, gap x j a b s = t+c := by
  obtain ⟨hl,hr⟩ := both hs ha
  let L := u.lock x.n w
  have hp : 0 < (L:Int) := by have : 0 < L := u.positive ..; omega
  simp only [Data.offsets,save,Data.a,Data.b,Data.c,Data.tags,compress,support_on _ hl,
    support_on _ hr,support_on _ hs,Data.carries,mapped,Int.pow_zero,Int.mul_one,
    gap,Input.sumAt]
  constructor
  · rintro ⟨t,ht,he⟩
    obtain ⟨e,he',hv⟩ := (residue (a:=u.a a) (b:=u.b b) (z:=u.c s) (t:=t) hp hc).mp
      (by rw [he,Int.sub_self]; exact Int.dvd_zero _)
    exact ⟨(t,e),mem_cross.mpr ⟨ht,he'⟩,by dsimp only; simp only [L,Data.a,Data.b,Data.c] at hv; omega⟩
  · rintro ⟨⟨t,e⟩,he,hv⟩
    obtain ⟨ht,he⟩ := mem_cross.mp he
    exact ⟨t,ht,h.certify hs ha ht hc ((residue hp hc).mpr
      ⟨e,he,by dsimp only at hv; simp only [L,Data.a,Data.b,Data.c]; omega⟩)⟩

theorem Valid.refresh (v : Valid x i r) (h : i ≤ j) (e : j ≤ x.b+1)
    (hu : Short (atStart x r i j) w) : Valid x j (refresh x r i j w) :=
  fun _ hs _ _ ha _ hc => (v.load h e hs ha hc).symm.trans (hu.saved hs ha hc _)

end MSSC.Chunks
