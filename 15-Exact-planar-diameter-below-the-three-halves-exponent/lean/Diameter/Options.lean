module

public import Diameter.Window

@[expose] public section

/-!
# Explicit numbering of the options in one window

Constant blocks use a prefix count of all changes, including every
long gap. Varying blocks use only changes at the finer scale and a pattern
number. The two number ranges are disjoint.
-/

namespace Diameter.Window

open Planar.Credit Planar.QCircuit

def prior (gaps : List Nat) (f : Nat → Nat) (i : Nat) :=
  total (fun t => if t < i then f t else 0) gaps

variable {gaps : List Nat} {f : Nat → Nat} {i j k : Nat}

theorem prior_le (gaps : List Nat) (f : Nat → Nat) (i : Nat) :
    prior gaps f i ≤ total f gaps := by
  apply total_le
  intro t _
  split <;> omega

theorem prior_mono (gaps : List Nat) (f : Nat → Nat) (ij : i ≤ j) :
    prior gaps f i ≤ prior gaps f j := by
  apply total_le
  intro t _
  split <;> split <;> omega

theorem prior_strict (hit : k ∈ gaps) (move : 0 < f k) (lo : i ≤ k) (hi : k < j) :
    prior gaps f i < prior gaps f j := by
  induction gaps with
  | nil => contradiction
  | cons a gaps ih =>
    have := prior_mono gaps f (show i ≤ j by omega)
    rw [prior,total,prior,total]
    unfold prior at this ih
    rcases List.mem_cons.mp hit with eq|mem
    · subst k; split <;> omega
    have := ih mem
    split <;> split <;> omega

variable {X : Type} {v : X → Nat → Int} {x y z : X}
  {I K L : Segment} {short long near : List Nat} {J P d e : Nat}

structure Partition (I : Segment) (short long : List Nat) : Prop where
  cover : ∀ i, Inside I i → i ∈ short ∨ i ∈ long
  inside : ∀ i ∈ short, Inside I i

def start (f : Nat → Nat) (short long : List Nat) (i : Nat) :=
  prior short f i + prior long (fun _ => 1) i

theorem start_lt (f : Nat → Nat) (short long : List Nat) (fee : total f short < J) (i : Nat) :
    start f short long i < J + long.length := by
  have s := prior_le short f i
  have t := prior_le long (fun _ => 1) i
  rw [total_const,Nat.one_mul] at t
  unfold start; omega

theorem stable (part : Partition I short long)
    (left : I.lo ≤ i) (right : j ≤ I.hi)
    (eq : start f short long i = start f short long j) :
    ∀ k, i ≤ k → k < j → f k = 0 := by
  intro k lo hi
  have p := prior_mono short f (show i ≤ j by omega)
  have q := prior_mono long (fun _ => 1) (show i ≤ j by omega)
  unfold start at eq
  rcases part.cover k ⟨by omega,by omega⟩ with s|l
  · apply Nat.eq_zero_of_not_pos
    intro pos
    have := prior_strict s pos lo hi
    omega
  · have := prior_strict (f:=fun _ => 1) l (Nat.lt_succ_self 0) lo hi
    omega

/-- Identical numbers for the first and last positions imply a constant
relative column on the entire block. -/
def flat (f : Nat → Nat) (short long : List Nat) (K : Segment) :=
  decide (start f short long K.lo = start f short long K.hi)

def Within (I K : Segment) := I.lo ≤ K.lo ∧ K.hi ≤ I.hi

def Tiny (short : List Nat) (K : Segment) := ∀ i, Inside K i → i ∈ short

def Disjoint (K L : Segment) := K = L ∨ K.hi < L.lo ∨ L.hi < K.lo

theorem short_moved (change : flat f short long K = false) :
    (∃ i ∈ short, Inside K i ∧ 0 < f i) ∨ ∃ i ∈ long, Inside K i := by
  apply Classical.byContradiction
  intro h
  have ls (t) (m : t ∈ short) :
      (if t < K.lo then f t else 0) = (if t < K.hi then f t else 0) := by
    have order := K.order
    split <;> split
    · rfl
    · omega
    · exact (Nat.eq_zero_of_not_pos (fun p => h (.inl ⟨t,m,⟨by omega,by omega⟩,p⟩))).symm
    · rfl
  have ll (t) (m : t ∈ long) :
      (if t < K.lo then 1 else 0) = (if t < K.hi then 1 else 0) := by
    have order := K.order
    by_cases hit : Inside K t
    · exact (h (.inr ⟨t,m,hit⟩)).elim
    unfold Inside at hit
    split <;> split <;> omega
  have s : prior short f K.lo = prior short f K.hi := total_congr _ _ _ ls
  have l : prior long (fun _ => 1) K.lo = prior long (fun _ => 1) K.hi := total_congr _ _ _ ll
  simp [flat,start,s,l] at change

theorem varying_gap (tiny : Tiny near K) (disjoint : ∀ i ∈ near, i ∉ long)
    (change : flat f short long K = false) : ∃ i ∈ near, Inside K i ∧ 0 < f i := by
  rcases short_moved change with ⟨j,_,a,w⟩|⟨j,l,a⟩
  · exact ⟨j,tiny _ a,a,w⟩
  exact (disjoint _ (tiny j a) l).elim

theorem distinct_varying (tk : Tiny near K) (tl : Tiny near L)
    (disjoint : ∀ i ∈ near, i ∉ long) (sep : Disjoint K L)
    (ck : flat f short long K = false) (cl : flat f short long L = false)
    (eq : prior near f K.lo = prior near f L.lo) : K = L := by
  rcases sep with h|h|h
  · exact h
  · obtain ⟨i,m,inside,pos⟩ := varying_gap tk disjoint ck
    have e := prior_strict m pos inside.1 (Nat.lt_trans inside.2 h)
    omega
  · obtain ⟨i,m,inside,pos⟩ := varying_gap tl disjoint cl
    have e := prior_strict m pos inside.1 (Nat.lt_trans inside.2 h)
    omega

def number (f : Nat → Nat) (short long near : List Nat) (J P : Nat) (K : Segment) (d : Nat) :=
  if flat f short long K then start f short long K.lo
  else J+long.length + prior near f K.lo * P + d

theorem number_lt {F : Nat} (fee : total f short < J) (few : total f near < F) (lt : d < P) (K : Segment) (long : List Nat) :
    number f short long near J P K d < J + long.length + F*P := by
  unfold number
  split
  · have := start_lt f short long fee K.lo
    omega
  · have t : prior near f K.lo+1 ≤ F := Nat.lt_of_le_of_lt (prior_le ..) few
    have := Nat.mul_le_mul_right P t
    rw [Nat.succ_mul] at this
    omega

theorem decode (fee : total f short < J) (dk : d < P) (el : e < P)
    (tk : Tiny near K) (tl : Tiny near L) (disjoint : ∀ i ∈ near, i ∉ long)
    (sep : Disjoint K L)
    (eq : number f short long near J P K d = number f short long near J P L e) :
    (flat f short long K = true ∧ flat f short long L = true ∧
      start f short long K.lo = start f short long L.lo) ∨
    (K = L ∧ d = e) := by
  have k := start_lt f short long fee K.lo
  have l := start_lt f short long fee L.lo
  unfold number at eq
  cases u : flat f short long K <;> cases v : flat f short long L <;>
    simp only [u,v,Bool.false_eq_true,ite_false,ite_true] at eq
  · have same : prior near f K.lo = prior near f L.lo := by
      rcases Nat.lt_trichotomy (prior near f K.lo) (prior near f L.lo) with h|h|h
      · have := Nat.mul_le_mul_right P h
        rw [Nat.succ_mul] at this
        omega
      · exact h
      · have := Nat.mul_le_mul_right P h
        rw [Nat.succ_mul] at this
        omega
    right
    exact ⟨distinct_varying tk tl disjoint sep u v same,by rw [same] at eq; omega⟩
  · omega
  · omega
  · exact .inl ⟨rfl,rfl,eq⟩

end Diameter.Window
