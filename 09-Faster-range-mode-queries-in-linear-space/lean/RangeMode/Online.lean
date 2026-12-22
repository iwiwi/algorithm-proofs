module

public import RangeMode.Exceptions

@[expose] public section

/-! Complete functional query for the high-space tradeoff. A single
contiguous array is the only input-dependent state. log parameters
and the small stride table are charged in headerWords. -/
namespace RangeMode.Shape
open Bucket Thin Digits

def countWords (z : Shape) := z.d * z.N
def hitRow (z : Shape) := z.cap + z.cap
def hitWords (z : Shape) := z.N * z.hitRow

def counters (z : Shape) (P : Prefixes) : Mem :=
  pack z.N fun i j => P i j

def thresholds (z : Shape) (A : List Nat) : Mem :=
  pack z.hitRow fun l =>
    append z.cap
      (fun i => (Threshold.column (A.drop l) i).len)
      (fun i => (Threshold.column (A.drop l) i).key)

def headerWords (z : Shape) := 64 + 6*(z.t+1)*(z.s+1)

def bodyWords (z : Shape) :=
  z.d + (z.countWords + (z.hitWords + (z.exWords + z.prodWords)))

def words (z : Shape) := z.headerWords + z.bodyWords

/-- Write blocks successively. Values beyond the allocated length are ignored. -/
def preprocess (z : Shape) (A : List Nat) : Mem :=
  let K := palette A z.g
  let P := prefixCount A K
  append z.d (fun i => K i)
    (append z.countWords (z.counters P)
      (append z.hitWords (z.thresholds A)
        (append z.exWords (z.exceptions P) (z.family P))))

def hitView (z : Shape) (mem : Mem) (l : Nat) : Threshold.Row := fun i =>
  let row := view mem (l*z.hitRow)
  ⟨(row i).toNat,(row (z.cap+i)).toNat⟩

def keyView (mem : Mem) : Keys := fun i => (mem i).toNat
def countView (z : Shape) (mem : Mem) : Prefixes := fun i j =>
  (mem (pair z.N i j)).toNat

theorem hitView_ok {z : Shape} {A : List Nat} {l : Nat} {mem : Mem}
    (hm : Agrees z.hitWords mem (z.thresholds A)) (hl : l < z.N) :
    ∀ i < 2^z.g, z.hitView mem l i = Threshold.column (A.drop l) i := by
  intro i hi
  have hrow := pack_at hm hl
  have ht := left_part hrow i hi
  have hv := right_part hrow i hi
  dsimp only [view] at ht hv
  simp only [hitView, view, ht, hv, Int.toNat_natCast]

theorem countView_ok {z : Shape} {P : Prefixes} {mem : Mem}
    (hm : Agrees z.countWords mem (z.counters P)) {i j : Nat} (hi : i < z.d) (hj : j < z.N) :
    z.countView mem i j = P i j := by
  have hp := hm _ (pair_lt hi hj)
  rw [counters, pack, pair_fst hj, pair_snd hj] at hp
  simp [countView,hp]

/-- This procedure has no input array argument and answers before seeing
    another interval. The views are base offsets, not copies. -/
def online (z : Shape) (mem : Mem) (l r : Nat) : Work Nat :=
  let counts := view mem z.d
  let hits := view counts z.countWords
  let ex := view hits z.hitWords
  let prod := view ex z.exWords
  Work.charge 40
    (answer (z.hitView hits l) (keyView mem) (z.countView counts)
      (tests (z.access prod l r)) (z.exception ex l r) z.g z.b z.L l r)

/-- The full correctness theorem. In particular `mem` can be the
    preprocessed image truncated at exactly bodyWords and zero-extended. -/
theorem online_exact {z : Shape} {A : List Nat} {mem : Mem} {l r : Nat}
    (fits : z.Fits A.length) (hm : Agrees z.bodyWords mem (z.preprocess A))
    (hlr : l < r) (hr : r ≤ A.length) :
    Exact A l r (z.online mem l r).val := by
  let K := palette A z.g
  let P := prefixCount A K
  let counts := view mem z.d
  let hits := view counts z.countWords
  let ex := view hits z.hitWords
  let prod := view ex z.exWords
  let row := z.hitView hits l
  let err := z.exception ex l r
  let q := z.access prod l r
  have hrN := Nat.lt_of_le_of_lt hr fits.size
  have hlN := Nat.lt_trans hlr hrN
  have hkeys := left_part hm
  have hc : Agrees z.countWords counts (z.counters P) := left_part (right_part hm)
  have hrow : ∀ i < 2^z.g, row i = Threshold.column (A.drop l) i :=
    hitView_ok (left_part (right_part (right_part hm))) hlN
  have hrest : Agrees (z.exWords+z.prodWords) ex (append z.exWords (z.exceptions P) (z.family P)) :=
    right_part (right_part (right_part hm))
  have herr := exception_ok (left_part hrest) hrN l
  have hq : Realizes q P z.N z.W z.B z.d z.L l r :=
    access_ok fits hlN hrN (right_part hrest)
  have hmax : ∀ idx, idx < z.d → (∀ j < z.d, score P l r j ≤ score P l r idx) →
      Exact A l r (merge row (keyView mem) (z.countView counts) z.g l r idx).val := by
    intro idx hi hbest
    have hv : keyView mem idx = K idx := by
      have he : mem idx = (K idx : Nat) := hkeys idx hi
      simp [keyView,he]
    have hh := merge_correct (keys := K) (g := z.g) (b := z.b) (high := idx) hlr hr
      (palette_covers fits.palette) hrow hbest
    change Exact A l r (merge row K P z.g l r idx).val at hh
    simp only [merge, score, countView_ok hc hi hlN, countView_ok hc hi hrN, hv]
    exact hh
  change Exact A l r (answer row (keyView mem) (z.countView counts)
    (tests q) err z.g z.b z.L l r).val
  unfold answer
  change (match err.val with
    | some i => i < z.d ∧ ∀ j < z.d, score P l r j ≤ score P l r i
    | none => l ∉ badRow P z.N z.W z.d z.L r) at herr
  cases he : err.val with
  | some i =>
    rw [he] at herr
    exact hmax i herr.1 herr.2
  | none =>
    rw [he] at herr
    have hg : l ∉ badRow P z.N z.W (2^z.b) z.L r := herr
    have hs := tests_spec (keys := K) fits.width fits.bins fits.span hlN (Nat.le_of_lt hlr) hg hq
    have hb : ∀ i < 2^z.b, score P l r i < 2^z.L := by
      intro i _
      dsimp only [P]
      rw [score_count K (Nat.le_of_lt hlr)]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (slice_count_bound _ _ _) List.count_le_length) fits.size
    have hwin := Search.climb_max hs hb
    exact hmax _ hwin.1 hwin.2

theorem self_exact {z : Shape} {A : List Nat} {l r : Nat} (fits : z.Fits A.length)
    (hlr : l < r) (hr : r ≤ A.length) :
    Exact A l r (z.online (z.preprocess A) l r).val :=
  online_exact fits (fun _ _ => rfl) hlr hr

def time (z : Shape) :=
  z.exbits*20 + z.L * (20 + (z.prodTime+8) + z.b * (10 + (z.prodTime+8))) + z.g*18 + 102

theorem online_time (z : Shape) (mem : Mem) (l r : Nat) :
    (z.online mem l r).time ≤ z.time := by
  let counts := view mem z.d
  let hits := view counts z.countWords
  let ex := view hits z.hitWords
  let prod := view ex z.exWords
  have ht := answer_time (z.hitView hits l) (keyView mem) (z.countView counts)
      (tests (z.access prod l r)) (z.exception ex l r) (z.prodTime+8) z.g z.b z.L l r
      (tests_time (z.access_time prod l r))
  have he := z.exception_time ex l r
  dsimp only [prod, ex, hits, counts] at ht he
  dsimp only [online,Work.charge,time]
  omega

end RangeMode.Shape
