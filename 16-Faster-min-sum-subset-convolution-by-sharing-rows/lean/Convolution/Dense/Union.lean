module

public import Convolution.Dense.Cyclic
public import Convolution.MaskCode

@[expose] public section
set_option autoImplicit false

/-!
A two-child recurrence for union convolution. The low branch uses the
zero slices. The other branch uses the sum of both slices. For a one
in the output the low product must be subtracted.
-/

namespace MSSC

abbrev Matrix := Point → Int
def line (f : Matrix) (a : Mask) (i : Nat) := f (a,i)

def hull (d m : Nat) (f g : Matrix) (z : Point) : Int :=
  total (cube d) fun a => total (cube d) fun b =>
    if cup a b = z.1 then cyclic m (line f a) (line g b) z.2 else 0

theorem hull_off {d m : Nat} (hm : 0 < m) (f g : Matrix) {z : Point} (h : z ∉ grid d m) :
    hull d m f g z = 0 := by
  apply total_vanish
  intro a ha
  apply total_vanish
  intro b hb
  split
  · rename_i he
    apply cyclic_off hm
    apply Nat.le_of_not_gt
    intro hz
    apply h
    exact mem_grid.mpr ⟨by rw [← he,cup_length,mem_cube.mp ha,mem_cube.mp hb,Nat.min_self],hz⟩
  · rfl

theorem hull_zero (m : Nat) (f g : Matrix) (r : Nat) :
    hull 0 m f g ([],r) = cyclic m (line f []) (line g []) r := by
  simp [hull,cube,draws,cup]

theorem hull_congr {d m : Nat} {f g f' g' : Matrix}
    (hf : ∀ z ∈ grid d m, f z = f' z) (hg : ∀ z ∈ grid d m, g z = g' z) :
    hull d m f g = hull d m f' g' := by
  funext z
  apply total_congr
  intro a ha
  apply total_congr
  intro b hb
  split
  · apply total_congr
    intro i hi
    apply total_congr
    intro j hj
    rw [line,line,hf _ (mem_cross.mpr ⟨ha,hi⟩),hg _ (mem_cross.mpr ⟨hb,hj⟩)]
    rfl
  · rfl

def slice (c : Bool) (f : Matrix) (z : Point) :=
  if c then f (false :: z.1,z.2) + f (true :: z.1,z.2) else f (false :: z.1,z.2)

theorem cyclic_add (m : Nat) (f g : Matrix) (a b : Mask) (r : Nat) :
    cyclic m (line (slice true f) a) (line (slice true g) b) r =
      cyclic m (line f (false::a)) (line g (false::b)) r +
      cyclic m (line f (false::a)) (line g (true::b)) r +
      (cyclic m (line f (true::a)) (line g (false::b)) r +
      cyclic m (line f (true::a)) (line g (true::b)) r) := by
  simp only [cyclic,← total_add]
  apply total_congr
  intro i _
  apply total_congr
  intro j _
  split <;> simp [line,slice,Int.add_mul,Int.mul_add] <;> omega

theorem total_two (d : Nat) (f : Mask → Int) :
    total (cube (d+1)) f =
      total (cube d) (fun a => f (false::a) + f (true::a)) := by
  rw [cube_succ,total_append,total_map,total_map,total_add]

theorem hull_step (d m : Nat) (f g : Matrix) (c : Bool) (a : Mask) (r : Nat) :
    hull (d+1) m f g (c::a,r) =
      if c then hull d m (slice true f) (slice true g) (a,r) -
        hull d m (slice false f) (slice false g) (a,r)
      else hull d m (slice false f) (slice false g) (a,r) := by
  cases c
  · simp only [hull,total_two,Bool.false_eq_true,↓reduceIte,cup_cons,List.cons.injEq,
      Bool.or_false,Bool.false_or,Bool.true_or,Bool.true_eq_false,false_and,true_and,Int.add_zero,total_zero]
    rfl
  · simp only [hull,total_two,↓reduceIte,← total_sub,← total_add]
    apply total_congr
    intro u _
    apply total_congr
    intro v _
    by_cases h : cup u v = a
    · simp [h,cyclic_add]
      change _ = _ - cyclic m (line f (false::u)) (line g (false::v)) r
      omega
    · simp [h]

theorem hull_bound {d m s : Nat} {f g : Matrix}
    (hf : ∀ z, (f z).natAbs ≤ s) (hg : ∀ z, (g z).natAbs ≤ s) (z : Point) :
    (hull d m f g z).natAbs ≤ 2^d*(2^d*(m*(m*(s*s)))) := by
  apply Nat.le_trans (abs_sum (b := 2^d*(m*(m*(s*s)))) ?_) (by simp)
  intro a _
  apply Nat.le_trans (abs_sum (b := m*(m*(s*s))) ?_) (by simp)
  intro b _
  split
  · exact cyclic_bound (fun _ => hf _) (fun _ => hg _) _
  · exact Nat.zero_le _

variable {I : Type} {n d m : I → Nat} {f g : I → Matrix}

theorem hull_short (pd : Poly n d) (sm : Small n m) (hf : ShortTable n f) (hg : ShortTable n g) :
    ShortTable n (fun i => hull (d i) (m i) (f i) (g i)) := by
  obtain ⟨a,ha,fa⟩ := hf.cap
  obtain ⟨b,hb,gb⟩ := hg.cap
  have ht := Small.pow2 (ha.add hb)
  have hd := Small.pow2 pd
  apply ShortTable.ofBound (hd.mul (hd.mul (sm.mul (sm.mul (ht.mul ht)))))
  intro i
  exact hull_bound
    (fun z => Nat.le_trans (fa i z) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    (fun z => Nat.le_trans (gb i z) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))

end MSSC
