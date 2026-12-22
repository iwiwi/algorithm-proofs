module

public import RangeMode.PackedFirst

@[expose] public section

namespace RangeMode.Packed.Plan
open Thin Digits

def offsets (z : Plan) (A : List Nat) (r : Nat) :=
  z.word (Blocks.inc (z.jumps A) (z.W^4) r)

def lowSpace (z : Plan) := Blocks.words (z.Q*z.C) z.N + z.Q*z.C

def lowMem (z : Plan) (A : List Nat) :=
  append (Blocks.words (z.Q*z.C) z.N)
    (Blocks.index (z.jumps A) (z.Q*z.C) (z.W^4) z.t)
    (fun r => z.offsets A r)

theorem low_size (z : Plan) : z.lowSpace = 4*z.N := by
  rw [lowSpace,Blocks.words,z.sq]; omega

def firstRead (z : Plan) (m : Mem) (i f : Nat) :=
  let b := (f-1)/z.t
  let u := (f-1)%z.t
  let r := pair z.C i b
  let packet := (view m (Blocks.words (z.Q*z.C) z.N) r).toNat
  Blocks.read m (z.Q*z.C) (z.W^4) z.t r u (z.unpack packet u)

theorem firstRead_ok {z : Plan} {A : List Nat} {m : Mem}
    (hm : Agrees z.lowSpace m (z.lowMem A)) {i f : Nat}
    (hi : i < z.Q) (hp : 0 < f) (hf : f ≤ z.F) :
    z.firstRead m i f = z.first A i f := by
  have hb : (f-1)/z.t < z.C := (Nat.div_lt_iff_lt_mul z.tpos).mpr (by rw [← z.f_eq]; omega)
  have hu := Nat.mod_lt (f-1) z.tpos
  let r := pair z.C i ((f-1)/z.t)
  have hr : r < z.Q*z.C := pair_lt hi hb
  have he := right_part hm _ hr
  have hw : ∀ u < z.t, Blocks.inc (z.jumps A) (z.W^4) r u < z.radix := by
    intro u _
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) z.wide.2.2.2
  dsimp only [firstRead]
  rw [he,Int.toNat_natCast,offsets,unpack_word hw hu]
  rw [Blocks.read_eq (left_part hm) (Nat.pow_pos z.wp) (z.jumps_mass A) hr hu
    (z.jumps_mono _ _ (Nat.zero_le _)) (z.jumps_mono _ _ (Nat.le_of_lt hu))]
  unfold r
  rw [jumps_eq hb,Nat.div_add_mod',Nat.sub_add_cancel hp]

/-- Both instances have constant-time individual reads. The charge of
128 in the search includes the predicate and accessor, as detailed
separately for each instance. -/
structure Shelf (z : Plan) where
  cells : Nat
  emit : List Nat → Mem
  read : Mem → Nat → Nat → Nat
  ok : ∀ {A : List Nat} {m : Mem}, Agrees cells m (emit A) → ∀ {i f : Nat},
    i < z.Q → 0 < f → f ≤ z.F → read m i f = z.first A i f

def basic (z : Plan) : Shelf z := ⟨z.lowSpace,z.lowMem,z.firstRead,firstRead_ok⟩

def step (z : Plan) (shelf : Shelf z) (m : Mem) (i j f : Nat) : Work Bool :=
  ⟨if f = 0 then false else if z.F < f then true else decide (j < shelf.read m i f),128⟩

def capped (z : Plan) (shelf : Shelf z) (m : Mem) (i j : Nat) := Search.boundary (z.step shelf m i j) (z.a+1) 0

theorem step_ok {z : Plan} {A : List Nat} {m : Mem}
    {shelf : Shelf z} (hm : Agrees shelf.cells m (shelf.emit A)) {i j : Nat}
    (hi : i < z.Q) (hj : j < z.Q) (f : Nat) :
    (z.step shelf m i j f).val = decide (Interior.raw A z.a z.b i j < f) := by
  by_cases h0 : f = 0
  · simp [step,h0]
  by_cases h1 : z.F < f
  · have hd := z.f_pow
    have he : Interior.raw A z.a z.b i j < f := Nat.lt_of_le_of_lt
      (Nat.min_le_left _ _) (by omega)
    simp [step,h0,h1,he]
  simp only [step,ite_eq_right h0,ite_eq_right h1,shelf.ok hm hi (by omega : 0 < f)
    (by omega : f ≤ z.F)]
  have ht := first_spec (A := A) (i := i) hj f
  have hv : j < z.first A i f ↔ Interior.raw A z.a z.b i j < f := by omega
  simp [hv]

theorem capped_ok {z : Plan} {A : List Nat} {m : Mem}
    {shelf : Shelf z} (hm : Agrees shelf.cells m (shelf.emit A)) {i j : Nat}
    (hi : i < z.Q) (hj : j < z.Q) :
    (z.capped shelf m i j).val = Interior.raw A z.a z.b i j := by
  have h := step_ok hm hi hj
  have hb : Interior.raw A z.a z.b i j ≤ z.F := by
    rw [z.f_pow]; exact Nat.min_le_left _ _
  have he : Interior.raw A z.a z.b i j < 0+2^(z.a+1) := by
    rw [Nat.pow_succ,← z.f_pow]; have := z.fp; omega
  have hx := Search.boundary_spec (test := z.step shelf m i j) (lo := 0) (h := z.a+1)
    (by rw [h]; simp) (by rw [h,decide_eq_true he])
  obtain ⟨_,_,hl,hr⟩ := hx
  rw [h,decide_eq_false_iff_not] at hl
  rw [h,decide_eq_true_eq] at hr
  unfold capped; omega

theorem capped_time (z : Plan) (shelf : Shelf z) (m : Mem) (i j : Nat) :
    (z.capped shelf m i j).time ≤ 138*(z.a+1)+2 := by
  rw [Nat.mul_comm 138]
  exact Search.boundary_time (test := z.step shelf m i j) (T := 128) (fun _ => Nat.le_refl _) _ _

theorem first_read_spec {z : Plan} {A : List Nat} {m : Mem}
    {shelf : Shelf z} (hm : Agrees shelf.cells m (shelf.emit A)) {i j f : Nat}
    (hi : i < z.Q) (hj : j < z.Q) (hp : 0 < f)
    (hf : f ≤ Interior.raw A z.a z.b i j) :
    let k := shelf.read m i f
    k ≤ j ∧ f ≤ Interior.raw A z.a z.b i k ∧
      ∀ v < k, Interior.raw A z.a z.b i v < f := by
  have hd : f ≤ z.F := by rw [z.f_pow]; exact Nat.le_trans hf (Nat.min_le_left _ _)
  rw [shelf.ok hm hi hp hd]
  have hk := (first_spec hj f).mpr hf
  refine ⟨hk,(first_spec (Nat.lt_of_le_of_lt hk hj) f).mp (Nat.le_refl _),?_⟩
  intro v hv
  exact Nat.lt_of_not_ge fun ht =>
    Nat.not_le_of_gt hv ((first_spec (Nat.lt_of_lt_of_le hv (Nat.le_trans hk (Nat.le_of_lt hj))) f).mpr ht)

end RangeMode.Packed.Plan
