module

public import Diameter.Price.Values

@[expose] public section

/-!
# Explicit Bellman iteration with possibly compressed proposals
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

variable {X : Type} {n k : Nat} {I : Index X n} {H : Graph X} {x y : X} {c : Int}

def step (I : Index X n) (f : Action X) (p : Table) :=
  let a := f p
  (keepMin I a.out).add (a.work+3)

def loop (I : Index X n) (f : Action X) : Nat → Meter Table
  | 0 => ⟨.empty,1⟩
  | t+1 => (loop I f t).next (step I f)

def sequence (I : Index X n) (f : Action X) (t : Nat) :=
  price I (loop I f t).out

variable {f : Action X} {xs : List X} {T t L : Nat}

theorem step_spec (ok : OffersFor I H f) (t : Nat) (x : X) (z : Int) :
    sequence I f (t+1) x ≤ z ↔ 0 ≤ z ∨ ∃ y c, H x y c ∧ c + sequence I f t y ≤ z := by
  unfold sequence
  rw [loop,next_out,step,add_out,min_spec,ok]

theorem run (ok : OffersFor I H f) : Sequence H (sequence I f) := by
  have zero (t : Nat) (x : X) : sequence I f t x ≤ 0 := by
    cases t with
    | zero => simp [sequence,loop,price,atVertex,Trie.key_empty]
    | succ i => exact (step_spec ok i _ _).mpr (.inl (Int.le_refl _))
  refine ⟨fun x => ?_,fun t x y c e => (step_spec ok ..).mpr
    (.inr ⟨_,_,e,Int.le_refl _⟩),?_,zero⟩
  · simp [sequence,loop,price,atVertex,Trie.key_empty]
  intro t x
  rcases (step_spec ok t x _).mp (Int.le_refl _) with h|⟨y,c,h,m⟩
  · exact .inl (Int.le_antisymm (zero ..) h)
  exact .inr ⟨_,_,h,Int.le_antisymm ((step_spec ok ..).mpr
    (.inr ⟨_,_,h,Int.le_refl _⟩)) m⟩

theorem correct (good : OffersFor I H f) (safe : Safe H) (cover : Covers H xs)
    (long : xs.length ≤ t+1) : Feasible H (price I (loop I f t).out) :=
  (run good).solves safe cover long

def volume {Y : Type} (a : Meter (List Y)) := a.work+a.out.length

def loopFee (k t L : Nat) := 1+(L+3+minFee k L+1)*t

theorem charged (cap : n ≤ 2^k) (I : Index X n) (f : Action X) (t : Nat)
    (per : ∀ s, volume (f s) ≤ L) : (loop I f t).work ≤ loopFee k t L := by
  unfold loopFee
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    let s := (loop I f t).out
    have hit := per s
    unfold volume at hit
    have b : minFee k (f s).out.length ≤ minFee k L :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    have w := Nat.le_trans (min_work cap I (f s).out) b
    rw [loop,next_work,step,add_work,Nat.mul_succ]
    unfold s at *
    omega

section

variable {Y : Type} {ys : List Y} {g : Y → Action X}

def together (ys : List Y) (g : Y → Action X) (s : Table) :=
  gatherAll ys (fun y => g y s)

def combine (ys : List Y) (R : Y → Graph X) : Graph X := fun u v c => ∃ y ∈ ys, R y u v c

theorem found_together (ys : List Y) (g : Y → Action X) (p : Table) (x : X) (z : Int) :
    Found (together ys g p).out x z ↔ ∃ y ∈ ys, Found (g y p).out x z := by
  simp only [Found,together,gatherAll_mem]
  grind

theorem combined {R : Y → Graph X} (ok : ∀ y ∈ ys, OffersFor I (R y) (g y)) :
    OffersFor I (combine ys R) (together ys g) := by
  intro p x z
  rw [found_together]
  constructor
  · rintro ⟨y,m,q⟩
    obtain ⟨a,c,e,l⟩ := (ok y m p _ _).mp q
    exact ⟨_,_,⟨y,m,e⟩,l⟩
  rintro ⟨a,c,⟨y,m,e⟩,l⟩
  exact ⟨y,m,(ok y m p _ _).mpr ⟨a,c,e,l⟩⟩

def gatherFee (p l : Nat) := 1+(3+p)*l+p*l

theorem gather {Z : Type} {r : Y → Meter (List Z)}
    (h : ∀ y ∈ ys, volume (r y) ≤ L) :
    volume (gatherAll ys r) ≤ gatherFee L ys.length := by
  unfold volume gatherAll gatherFee
  rw [show (ys.flatMap (fun y => (r y).out)).length =
      total (fun y => (r y).out.length) ys from gatherAll_len r]
  refine Nat.add_le_add (Nat.add_le_add_left (total_bound _ ?_) _) (total_bound _ ?_)
  · intro x m; have := h x m;unfold volume at this;omega
  intro x m; have := h x m;unfold volume at this;omega

end

end Diameter.Price
