module

public import RangeMode.Words

@[expose] public section

/-! Key and index fields, including sentinels and a bias for the signed
suffix of the image. The memory representation has one natural word per
cell, even for full-width input keys. -/
namespace RangeMode

def Unsigned (m : Thin.Mem) (n M : Nat) := ∀ i < n, 0 ≤ m i ∧ m i < (M : Int)

theorem unsigned_pack {f : Nat → Thin.Mem} {n w M : Nat}
    (h : ∀ i < n, Unsigned (f i) w M) : Unsigned (Thin.pack w f) (n*w) M := by
  intro i hi
  have hw := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  exact h _ ((Nat.div_lt_iff_lt_mul hw).mpr hi) _ (Nat.mod_lt _ hw)

theorem unsigned_append {a b : Thin.Mem} {m n M : Nat} (ha : Unsigned a m M) (hb : Unsigned b n M) :
    Unsigned (Thin.append m a b) (m+n) M := by
  intro i hi
  rw [Thin.append]
  split
  · exact ha i (by assumption)
  · exact hb _ (by omega)

theorem earliest_fields {M : Nat} (xs : List Nat) (f : Nat)
    (hp : 0 < M) (keys : ∀ x ∈ xs, x < M) :
    (Threshold.earliest f xs).len ≤ xs.length + 1 ∧ (Threshold.earliest f xs).key < M := by
  induction xs with
  | nil => simp [Threshold.earliest, hp]
  | cons x xs ih =>
    obtain ⟨hl,hk⟩ := ih (fun y hy => keys y (List.mem_cons_of_mem _ hy))
    have hx := keys x List.mem_cons_self
    rw [Threshold.earliest,List.length_cons]
    dsimp only
    split <;> dsimp <;> omega

theorem palette_fields {M g : Nat} {A : List Nat}
    (hp : 0 < M) (keys : ∀ x ∈ A, x < M) (i : Nat) : palette A g i < M := by
  unfold palette
  cases he : (heavy A (2^g) A)[i]? with
  | none => exact hp
  | some x => exact keys x (((heavy_spec _ _ _).2 x).mp (List.mem_of_getElem? he)).1

namespace Shape
open Thin Directory Bucket

theorem marks_fields (z : Shape) (P : Prefixes) (r i : Nat) : z.atMark P r i ≤ z.N := by
  unfold atMark
  cases he : (z.marks P r)[i]? with
  | none => exact Nat.le_refl _
  | some x =>
    have hx := List.mem_of_getElem? he
    simp only [marks,sorted,List.mem_mergeSort,badRow,mem_concat,List.mem_map] at hx
    obtain ⟨p,_,h,_,c,_,s,_,rfl⟩ := hx
    dsimp only [Option.getD_some,errorSlot]
    cases hs : (order z.N (lhs P p c (2^h)))[z.W * rightBins z.N z.W
      (lhs P p c (2^h)) (diff P p c r) + s]? with
    | none => exact Nat.le_refl _
    | some y =>
      have hy : y ∈ order z.N (lhs P p c (2^h)) := List.mem_of_getElem? hs
      simp only [order, List.mem_mergeSort, List.mem_range] at hy
      exact Nat.le_of_lt hy

def fieldWords (z : Shape) := z.d + (z.countWords + (z.hitWords + z.exWords))

def fields (z : Shape) (A : List Nat) : Mem :=
  let K := palette A z.g
  let P := prefixCount A K
  append z.d (fun i => K i)
    (append z.countWords (z.counters P)
      (append z.hitWords (z.thresholds A) (z.exceptions P)))

theorem field_bound {z : Shape} {A : List Nat} {M : Nat} (fits : z.Fits A.length)
    (hd : z.d ≤ z.N) (hn : z.N < M) (keys : ∀ x ∈ A, x < M) :
    Unsigned (z.fields A) z.fieldWords M := by
  let P := prefixCount A (palette A z.g)
  have hm : 0 < M := Nat.zero_lt_of_lt hn
  have hlen := fits.size
  apply unsigned_append
  · intro i _
    have hi := palette_fields (g := z.g) hm keys i
    dsimp only
    omega
  apply unsigned_append
  · apply unsigned_pack
    intro i _ j _
    have hu : P i j ≤ (A.take j).length := List.count_le_length
    have hv : (A.take j).length ≤ A.length := by rw [List.length_take]; omega
    change 0 ≤ (P i j : Int) ∧ (P i j : Int) < (M : Int)
    omega
  apply unsigned_append
  · apply unsigned_pack
    intro l _
    have ht := fun i => earliest_fields (A.drop l) (i+1) hm
      (fun x hx => keys x (List.mem_of_mem_drop hx))
    apply unsigned_append
    · intro i _
      have hi := (ht i).1
      rw [List.length_drop] at hi
      dsimp only [Threshold.column]
      omega
    · intro i _
      have hi := (ht i).2
      dsimp only [Threshold.column]
      omega
  · apply unsigned_pack
    intro r _
    apply unsigned_append
    · intro i _
      have hi := marks_fields z P r i
      change 0 ≤ (z.atMark P r i : Int) ∧ (z.atMark P r i : Int) < (M : Int)
      omega
    · intro i _
      have hp : 0 < z.d := Nat.pow_pos (by decide)
      have hi := (champion_spec hp (score P (z.atMark P r i) r)).1
      change 0 ≤ (champion (score P (z.atMark P r i) r) z.d : Int) ∧
        (champion (score P (z.atMark P r i) r) z.d : Int) < (M : Int)
      omega

theorem append_assoc_mem (n m : Nat) (a b c : Mem) :
    append n a (append m b c) = append (n+m) (append n a b) c := by
  funext i
  simp only [append]
  split <;> split <;> (try split)
  all_goals first | rfl | omega | rw [Nat.sub_sub]

theorem preprocess_eq (z : Shape) (A : List Nat) :
    z.preprocess A = append z.fieldWords (z.fields A)
      (z.family (prefixCount A (palette A z.g))) := by
  simp only [preprocess,fields,fieldWords, ← append_assoc_mem]

theorem body_eq (z : Shape) : z.bodyWords = z.fieldWords + z.prodWords := by
  unfold bodyWords fieldWords
  omega

def bias (z : Shape) (i : Nat) : Int := if i < z.fieldWords then 0 else z.N
def encode (z : Shape) (m : Mem) (i : Nat) := (m i + z.bias i).toNat
def decode (z : Shape) (m : Nat → Nat) : Mem := fun i => (m i : Int) - z.bias i

end Shape

namespace Plan
open Shape Thin

theorem encode_spec {p : Plan} {M : Nat} {A : List Nat} (h : p.ThinEnough)
    (fits : p.shape.Fits A.length) (hn : 2*p.N < M) (keys : ∀ x ∈ A, x < M) :
    let z := p.shape
    let m := z.encode (z.preprocess A)
    (∀ i < z.bodyWords, m i < M) ∧ Agrees z.bodyWords (z.decode m) (z.preprocess A) := by
  let z := p.shape
  have hd : z.d ≤ z.N := by
    have hl := narrow h
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : p.b ≤ p.L)
  have hz : z.N = p.N := rfl
  have hf := field_bound fits hd (by omega : z.N < M) keys
  have hs := product_word_bound h (prefixCount A (palette A z.g))
  have hu : ∀ i < z.bodyWords, 0 ≤ z.preprocess A i + z.bias i ∧
      z.preprocess A i + z.bias i < (M : Int) := by
    intro i hi
    rw [body_eq] at hi
    rw [preprocess_eq, append, bias]
    split
    · have hv := hf i (by assumption)
      simpa using hv
    · rename_i hbad
      have hw := hs (i - z.fieldWords) (by change i - z.fieldWords < z.prodWords; omega)
      change (z.family (prefixCount A (palette A z.g)) (i-z.fieldWords)).natAbs ≤ p.N at hw
      omega
  constructor
  · intro i hi
    have hw := hu i hi
    change (z.preprocess A i + z.bias i).toNat < M
    omega
  · intro i hi
    have hw := hu i hi
    change ((z.preprocess A i + z.bias i).toNat : Int) - z.bias i = z.preprocess A i
    omega

end Plan
end RangeMode
