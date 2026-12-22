module

public import RangeMode.Layout
public import RangeMode.Euclid

@[expose] public section

/-! Finite linear maps. Extensionality is required only inside the
declared input and output lengths. Tensor axes use row-major order. -/
namespace RangeMode.Tensor
open Thin Digits Euclid

def IsForm (n : Nat) (f : VectorI → Int) : Prop :=
  (∀ x y, Agrees n x y → f x = f y) ∧
  (∀ (a : Int) x y, f (fun i => a*x i + y i) = a*f x + f y)

def spike (i : Nat) : VectorI := fun j => if j = i then 1 else 0

theorem linear_zero {n : Nat} {f : VectorI → Int} (h : IsForm n f) :
    f (fun _ => 0) = 0 := by
  have e := h.2 1 (fun _ => 0) (fun _ => 0)
  simp only [Int.one_mul, Int.zero_add] at e
  omega

theorem linear_sum {n : Nat} {f : VectorI → Int} (h : IsForm n f) (m : Nat)
    (x : VectorI) (y : Matrix) :
    f (fun j => sumI m (fun i => x i * y i j)) = dot m x (fun i => f (y i)) := by
  induction m with
  | zero => exact linear_zero h
  | succ m ih =>
    simp only [sumI, dot] at *
    simp only [Int.add_comm (sumI _ _) (x m * _)]
    rw [h.2, ih]

theorem linear_dot {n : Nat} {f : VectorI → Int} (h : IsForm n f) (x : VectorI) :
    f x = dot n x (fun i => f (spike i)) := by
  rw [← linear_sum h n x spike]
  apply h.1
  intro j hj
  dsimp only
  symm
  apply Eq.trans _ (sum_single hj (x j))
  apply sumI_congr
  intro i _
  by_cases e : j = i
  · subst j; simp [spike]
  · simp [spike,e]

theorem linear_exchange {n m : Nat} {f g : VectorI → Int} (hf : IsForm n f)
    (hg : IsForm m g) (X : Matrix) :
    f (fun i => g (X i)) = g (fun j => f (fun i => X i j)) := by
  let c : VectorI := fun i => f (spike i)
  have e : ∀ x, f x = dot n c x := fun x => (linear_dot hf x).trans (sym n x c)
  rw [e]
  symm
  have eq : (fun j => f (fun i => X i j)) = (fun j => sumI n (fun i => c i * X i j)) :=
    funext fun _ => e _
  rw [eq,linear_sum hg]

theorem coord {i n : Nat} (hi : i < n) : IsForm n (fun x => x i) :=
  ⟨fun _ _ h => h i hi,fun _ _ _ => rfl⟩

theorem linear_add {n : Nat} {f g : VectorI → Int} (hf : IsForm n f) (hg : IsForm n g) :
    IsForm n (fun x => f x + g x) := by
  refine ⟨fun x y h => by dsimp only; rw [hf.1 x y h, hg.1 x y h],?_⟩
  intro a x y
  dsimp only
  rw [hf.2,hg.2,Int.mul_add]; omega

theorem linear_sub {n : Nat} {f g : VectorI → Int} (hf : IsForm n f) (hg : IsForm n g) :
    IsForm n (fun x => f x - g x) := by
  refine ⟨fun x y h => by dsimp only; rw [hf.1 x y h, hg.1 x y h],?_⟩
  intro a x y
  dsimp only
  rw [hf.2,hg.2,Int.mul_sub]; omega

theorem linear_const (n : Nat) : IsForm n (fun _ => 0) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => by simp⟩

theorem linear_total {n m : Nat} {f : Nat → VectorI → Int}
    (hf : ∀ i < m, IsForm n (f i)) : IsForm n (fun x => sumI m fun i => f i x) := by
  induction m with
  | zero => exact linear_const n
  | succ m ih => exact linear_add (ih (fun i hi => hf i (by omega))) (hf m (by omega))

theorem linear_pre {m n : Nat} {f : VectorI → Int} {g : VectorI → VectorI}
    (hf : IsForm m f) (hg : ∀ i < m, IsForm n (fun x => g x i)) :
    IsForm n (fun x => f (g x)) := by
  constructor
  · intro x y he
    exact hf.1 _ _ (fun i hi => (hg i hi).1 x y he)
  · intro a x y
    rw [← hf.2 a (g x) (g y)]
    exact hf.1 _ _ (fun i hi => (hg i hi).2 a x y)

structure Axis where
  src : Nat
  dst : Nat
  op : VectorI → VectorI

def OK (L : Axis) := 0 < L.src ∧ 0 < L.dst ∧ ∀ i < L.dst, IsForm L.src (fun x => L.op x i)

def src : List Axis → Nat
  | [] => 1
  | l :: ls => l.src * src ls

def dst : List Axis → Nat
  | [] => 1
  | l :: ls => l.dst * dst ls

/-- All suffix vectors for the leading input coordinates are tabulated
    once. The table size and operation count are developed separately. -/
def run : List Axis → VectorI → VectorI
  | [], x => x
  | l :: ls, x => fun z =>
      l.op (fun i => run ls (view x (i*src ls)) (z % dst ls)) (z / dst ls)

def Good (ls : List Axis) : Prop := ∀ l ∈ ls, OK l

theorem good_cons {l : Axis} {ls : List Axis} :
    Good (l :: ls) ↔ OK l ∧ Good ls := by simp [Good]

theorem good_sizes {ls : List Axis} (h : Good ls) :
    0 < src ls ∧ 0 < dst ls := by
  induction ls with
  | nil => exact ⟨by decide,by decide⟩
  | cons l ls ih =>
    obtain ⟨hl,hs⟩ := good_cons.mp h
    exact ⟨Nat.mul_pos hl.1 (ih hs).1,Nat.mul_pos hl.2.1 (ih hs).2⟩

theorem run_form {ls : List Axis} (h : Good ls) {z : Nat} (hz : z < dst ls) :
    IsForm (src ls) (fun x => run ls x z) := by
  induction ls generalizing z with
  | nil => exact coord hz
  | cons l ls ih =>
    obtain ⟨hl,hs⟩ := good_cons.mp h
    have hp := (good_sizes hs).2
    have hf := hl.2.2 _ ((Nat.div_lt_iff_lt_mul hp).mpr hz)
    unfold run
    apply linear_pre hf
    intro i hi
    apply linear_pre (ih hs (Nat.mod_lt z hp))
    intro j hj
    exact coord (pair_lt hi hj)

theorem run_congr {ls : List Axis} {x y : VectorI} (h : Good ls) (he : Agrees (src ls) x y) :
    Agrees (dst ls) (run ls x) (run ls y) :=
  fun _ hz => (run_form h hz).1 x y he

def eye (d : Nat) : Axis := ⟨d,d,fun x => x⟩

theorem eye_ok {d : Nat} (hd : 0 < d) : OK (eye d) :=
  ⟨hd,hd,fun _ hi => coord hi⟩

theorem run_eye (n d : Nat) (x : VectorI) :
    run (List.replicate n (eye d)) x = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have he : src (List.replicate n (eye d)) = dst (List.replicate n (eye d)) := by
      clear ih; induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ,src,dst,ih]; rfl
    funext z
    rw [List.replicate_succ, run]
    change run _ (view x (z / dst (List.replicate n (eye d)) *
      src (List.replicate n (eye d)))) (z % dst (List.replicate n (eye d))) = x z
    rw [ih, view, he, Nat.mul_comm, Nat.div_add_mod]

end RangeMode.Tensor
