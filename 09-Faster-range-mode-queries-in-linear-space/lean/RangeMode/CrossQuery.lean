module

public import RangeMode.CrossIndex
public import RangeMode.DeepQuery

@[expose] public section

namespace RangeMode.Cross
open Probe Packed Thin Digits Deep

namespace Grid
open Fringe

structure Joint (p : Grid) (z : Config) : Prop where
  good : p.Funded
  eqB : p.s.B = z.B
  eqF : p.F = z.F
  eqQ : p.Q = z.Q

def body (p : Grid) (z : Config) (n : Nat) :=
  Positions.words n + (z.D + (z.highSpace + p.size))
def words (p : Grid) (z : Config) (n : Nat) := p.body z n + 256+z.frame.p.l^2*256
def build (p : Grid) (z : Config) (A : List Nat) : Mem :=
  append (Positions.words A.length) (Positions.write A)
    (append z.D (fun k => z.keyAt A k)
      (append z.highSpace (z.highMem (z.matrix A)) (p.image A)))

def choose (p : Grid) (z : Config) (a : Positions.Access) (low : Mem) (n i j : Nat)
    (big : Work Best) : Work Best :=
  Work.charge (64+big.time) (if z.F < big.val.freq then ⟨big.val,4⟩
    else p.readLow low a n i j)

theorem choose_spec {p : Grid} {z : Config} {A : List Nat} {a : Positions.Access} {low : Mem}
    {i j : Nat} (h : p.Joint z) (hn : A.length < z.Q*z.B) (ha : Positions.Correct A a)
    (hm : Agrees p.size low (p.image A)) (hij : i ≤ j) (hj : j < z.Q)
    (hr : j*z.B ≤ A.length) {big : Work Best}
    (fit : Fits (freq A (i*z.B) (j*z.B)) big.val)
    (hmax : max (min z.F (peak A (i*z.B) (j*z.B))) big.val.freq = peak A (i*z.B) (j*z.B))
    (ht : big.time ≤ z.frame.highTime z.B+1024) :
    let out := p.choose z a low A.length i j big
    Opt A (i*z.B) (j*z.B) out.val ∧ out.time ≤ z.frame.highTime z.B+7000*z.B+2000 := by
  simp only [choose]
  split
  · exact ⟨⟨fit,by dsimp only [Work.charge]; omega⟩,by dsimp only [Work.charge]; omega⟩
  · have hc : p.s.top A i j ≤ p.F := by rw [Spec.top,h.eqB,h.eqF]; omega
    have hv := low_spec h.good (by apply Nat.lt_of_lt_of_le _ p.extent; rw [h.eqQ,h.eqB]; exact hn) hm ha hij
      (h.eqQ.symm ▸ hj) (h.eqB.symm ▸ hr) hc
    rw [h.eqB] at hv
    exact ⟨hv.1,Nat.le_trans (Nat.add_le_add_left hv.2 _) (by omega)⟩

def interior (p : Grid) (z : Config) (n : Nat) (mem : Mem) (i j : Nat) : Work Best :=
  let keys := view mem (Positions.words n)
  let data := view keys z.D
  let low := view data z.highSpace
  p.choose z (Positions.read n mem) low n i j (z.high keys data i j)

theorem interior_spec {p : Grid} {z : Config} {A : List Nat} {mem : Mem} {i j : Nat}
    (h : p.Joint z) (hn : A.length < z.Q*z.B) (hm : Agrees (p.body z A.length) mem (p.build z A))
    (hij : i ≤ j) (hj : j < z.Q) (hr : j*z.B ≤ A.length) :
    let out := p.interior z A.length mem i j
    Opt A (i*z.B) (j*z.B) out.val ∧ out.time ≤ z.frame.highTime z.B+7000*z.B+2000 := by
  let keys := view mem (Positions.words A.length)
  let data := view keys z.D
  let low := view data z.highSpace
  let big := z.high keys data i j
  have hk : Agrees z.D keys (fun k => z.keyAt A k) := left_part (right_part hm)
  have hc : Agrees z.highSpace data (z.highMem (z.matrix A)) := left_part (right_part (right_part hm))
  have hd : Agrees p.size low (p.image A) := right_part (right_part (right_part hm))
  obtain ⟨⟨k,hx,he,hf⟩,ht⟩ := Frame.high_spec (keys := keys) z.enabled z.tabs
    (Config.counts_actual hn) hc hij hj
  obtain ⟨hfit,hmax⟩ := Config.cap_high hn hij hx
  change big.val.freq = _ at hf
  have he' : big.val.key = z.keyAt A k := by
    change big.val.key = _ at he
    simp only [hk k hx.1,Int.toNat_natCast] at he
    exact he
  refine choose_spec (big := big) h hn (Positions.read_correct (left_part hm)) hd hij hj hr ?_ ?_ ht
  · unfold Fits; rw [he',hf]; exact hfit
  · rw [hf]; exact hmax

def query (p : Grid) (z : Config) (n : Nat) (mem : Mem) (l r : Nat) : Work Nat :=
  let i := l/z.B+1
  let j := r/z.B
  if i ≤ j then Linear.finish n mem l (i*z.B) (j*z.B) r (p.interior z n mem i j)
  else Linear.finish n mem l l l r ⟨⟨0,0⟩,4⟩

theorem finish_spec {A : List Nat} {p : Grid} {z : Config} {mem : Mem} {l u v r : Nat}
    (hm : Agrees (p.body z A.length) mem (p.build z A))
    (hl : l < r) (hr : r ≤ A.length) (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r)
    (hu' : u-l ≤ z.B) (hv' : r-v ≤ z.B)
    {seed : Work Best} (ho : Opt A u v seed.val) (ht : seed.time ≤ z.frame.highTime z.B+7000*z.B+2000) :
    let out := Linear.finish A.length mem l u v r seed
    Exact A l r out.val ∧ out.time ≤ z.frame.highTime z.B+10000*z.B+3000 := by
  obtain ⟨hx,hc⟩ := expand_spec (Positions.read_correct (left_part hm)) hu huv hv hr ho
  have hb := z.bp
  exact ⟨hx.exact hl hr,by dsimp only [Linear.finish]; omega⟩

theorem query_spec {A : List Nat} {p : Grid} {z : Config} {mem : Mem} {l r : Nat}
    (h : p.Joint z) (hn : A.length < z.Q*z.B) (hm : Agrees (p.body z A.length) mem (p.build z A))
    (hl : l < r) (hr : r ≤ A.length) :
    let out := p.query z A.length mem l r
    Exact A l r out.val ∧ out.time ≤ z.frame.highTime z.B+10000*z.B+3000 := by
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
    obtain ⟨ho,ht⟩ := interior_spec h hn hm hij hj (Nat.le_trans hv hr)
    exact finish_spec hm hl hr (Nat.le_of_lt hu) (Nat.mul_le_mul_right _ hij) hv
      (by omega) (by omega) ho ht
  · have hji : j ≤ l/z.B := by dsimp [j]; omega
    have hvj : j*z.B ≤ l := Nat.le_trans (Nat.mul_le_mul_right _ hji) (Nat.div_mul_le_self _ _)
    have ho : Opt A l l ⟨0,0⟩ := ⟨Nat.zero_le _,(empty_peak A (Nat.le_refl _)).symm⟩
    exact finish_spec hm hl hr (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_lt hl)
      (by omega) (by omega) (seed := ⟨⟨0,0⟩,4⟩) ho (by dsimp only; omega)

end Grid

end RangeMode.Cross
