module

public import RangeMode.DeepLow

@[expose] public section

namespace RangeMode.Deep
open Thin Fringe Interior

namespace Config

def highSpace (z : Config) := z.frame.upperSize z.B
def highMem (z : Config) := z.frame.upperData z.B
def high (z : Config) := z.frame.high z.B

def body (z : Config) (n : Nat) := Positions.words n + (z.D + (z.highSpace + z.lc))
def words (z : Config) (n : Nat) := body z n + 256+z.frame.p.l^2*256
def build (z : Config) (A : List Nat) : Mem :=
  append (Positions.words A.length) (Positions.write A)
    (append z.D (fun k => z.keyAt A k)
      (append z.highSpace (z.highMem (z.matrix A)) (z.table A)))

def resolve (z : Config) (a : Positions.Access) (low : Mem) (n i j : Nat)
    (big : Work Best) : Work Best :=
  let cap := z.capped low i j
  Work.charge (64+big.time+cap.time)
    (if cap.val ≤ big.val.freq then ⟨big.val,4⟩
     else Work.charge 160 (Interior.restore a n z.b i (z.read low i cap.val) cap.val))

theorem resolve_spec {z : Config} {A : List Nat} {a : Positions.Access} {low : Mem}
    {i j : Nat} (ha : Positions.Correct A a)
    (hm : Agrees z.lc low (z.table A)) (hi : i < z.Q) (hj : j < z.Q)
    (hr : j*z.B ≤ A.length) {big : Work Best}
    (fit : Fits (freq A (i*z.B) (j*z.B)) big.val)
    (hmax : max (min z.F (peak A (i*z.B) (j*z.B))) big.val.freq = peak A (i*z.B) (j*z.B))
    (ht : big.time ≤ z.frame.highTime z.B+1024) :
    let out := z.resolve a low A.length i j big
    Opt A (i*z.B) (j*z.B) out.val ∧ out.time ≤ z.frame.highTime z.B+1000*z.B+2000 := by
  have hu := capped_ok hm hi hj
  have hs := z.capped_time low i j
  have hb := z.room
  rw [z.f_pow,z.b_pow] at hmax
  rw [z.b_pow] at hr fit ht hb ⊢
  change max (Interior.raw A z.a z.b i j) big.val.freq = _ at hmax
  simp only [resolve,hu]
  split
  · exact ⟨⟨fit,by dsimp only [Work.charge]; omega⟩,by dsimp only [Work.charge]; omega⟩
  · have hp : 0 < Interior.raw A z.a z.b i j := by omega
    obtain ⟨hk,hv,hz⟩ := first_read_spec hm hi hj hp (Nat.le_refl _)
    have hopt : peak A (i*2^z.b) (j*2^z.b) = Interior.raw A z.a z.b i j := by omega
    obtain ⟨ho,hrc⟩ := restore_spec ha hr hp hopt hk hv hz
    exact ⟨ho,by dsimp only [Work.charge]; omega⟩

def interior (z : Config) (n : Nat) (mem : Mem) (i j : Nat) : Work Best :=
  let keys := view mem (Positions.words n)
  let data := view keys z.D
  let low := view data z.highSpace
  z.resolve (Positions.read n mem) low n i j
    (z.high keys data i j)

theorem interior_spec {z : Config} {A : List Nat} {mem : Mem} {i j : Nat}
    (hn : A.length < z.Q*z.B) (hm : Agrees (z.body A.length) mem (z.build A))
    (hij : i ≤ j) (hj : j < z.Q) (hr : j*z.B ≤ A.length) :
    let out := z.interior A.length mem i j
    Opt A (i*z.B) (j*z.B) out.val ∧ out.time ≤ z.frame.highTime z.B+1000*z.B+2000 := by
  let keys := view mem (Positions.words A.length)
  let data := view keys z.D
  let low := view data z.highSpace
  let big := z.high keys data i j
  have hk : Agrees z.D keys (fun k => z.keyAt A k) := left_part (right_part hm)
  have hc : Agrees z.highSpace data (z.highMem (z.matrix A)) := left_part (right_part (right_part hm))
  have hd : Agrees z.lc low (z.table A) := right_part (right_part (right_part hm))
  have hi := Nat.lt_of_le_of_lt hij hj
  obtain ⟨⟨k,hx,he,hf⟩,ht⟩ := Frame.high_spec (keys := keys) z.enabled z.tabs (counts_actual hn) hc hij hj
  obtain ⟨hfit,hmax⟩ := cap_high hn hij hx
  change big.val.freq = _ at hf
  have he' : big.val.key = z.keyAt A k := by
    change big.val.key = _ at he
    simp only [hk k hx.1,Int.toNat_natCast] at he
    exact he
  refine resolve_spec (big := big) (Positions.read_correct (left_part hm)) hd hi hj hr ?_ ?_ ht
  · unfold Fits; rw [he',hf]; exact hfit
  · rw [hf]; exact hmax

def query (z : Config) (n : Nat) (mem : Mem) (l r : Nat) : Work Nat :=
  let i := l/z.B+1
  let j := r/z.B
  if i ≤ j then Linear.finish n mem l (i*z.B) (j*z.B) r (z.interior n mem i j)
  else Linear.finish n mem l l l r ⟨⟨0,0⟩,4⟩

theorem finish_spec {A : List Nat} {z : Config} {mem : Mem} {l u v r : Nat}
    (hm : Agrees (z.body A.length) mem (z.build A))
    (hl : l < r) (hr : r ≤ A.length) (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r)
    (hu' : u-l ≤ z.B) (hv' : r-v ≤ z.B)
    {seed : Work Best} (ho : Opt A u v seed.val) (ht : seed.time ≤ z.frame.highTime z.B+1000*z.B+2000) :
    let out := Linear.finish A.length mem l u v r seed
    Exact A l r out.val ∧ out.time ≤ z.frame.highTime z.B+4000*z.B+3000 := by
  obtain ⟨hx,hc⟩ := expand_spec (Positions.read_correct (left_part hm)) hu huv hv hr ho
  have hb := z.bp
  exact ⟨hx.exact hl hr,by dsimp only [Linear.finish]; omega⟩

theorem query_spec {A : List Nat} {z : Config} {mem : Mem} {l r : Nat}
    (hn : A.length < z.Q*z.B) (hm : Agrees (z.body A.length) mem (z.build A))
    (hl : l < r) (hr : r ≤ A.length) :
    let out := z.query A.length mem l r
    Exact A l r out.val ∧ out.time ≤ z.frame.highTime z.B+4000*z.B+3000 := by
  let i := l/z.B+1
  let j := r/z.B
  have hj : j < z.Q := (Nat.div_lt_iff_lt_mul z.bp).mpr (by omega)
  have hv : j*z.B ≤ r := Nat.div_mul_le_self _ _
  have hv' : r < j*z.B+z.B := by
    have hm' := Nat.mod_lt r z.bp
    have he := Nat.div_add_mod' r z.B
    dsimp [j]; omega
  have hu : l < i*z.B := by
    have hm' := Nat.mod_lt l z.bp
    have he := Nat.div_add_mod' l z.B
    dsimp [i]; rw [Nat.succ_mul]; omega
  have hu' : i*z.B ≤ l+z.B := by
    dsimp [i]; rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  unfold query
  dsimp only
  split
  · rename_i hij
    change i ≤ j at hij
    obtain ⟨ho,ht⟩ := interior_spec hn hm hij hj (Nat.le_trans hv hr)
    exact finish_spec hm hl hr (Nat.le_of_lt hu) (Nat.mul_le_mul_right _ hij) hv
      (by omega) (by omega) ho ht
  · have hji : j ≤ l/z.B := by dsimp [j]; omega
    have hvj : j*z.B ≤ l := Nat.le_trans (Nat.mul_le_mul_right _ hji) (Nat.div_mul_le_self _ _)
    have ho : Opt A l l ⟨0,0⟩ := ⟨Nat.zero_le _,(empty_peak A (Nat.le_refl _)).symm⟩
    exact finish_spec hm hl hr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_lt hl)
      (by omega) (by omega) (seed := ⟨⟨0,0⟩,4⟩) ho (by dsimp only; omega)

end Config

end RangeMode.Deep
