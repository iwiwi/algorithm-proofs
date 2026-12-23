module

public import Convolution.Pivot.Halve

@[expose] public section
set_option autoImplicit false

/-! Select at most m original equations. A pivot row is for future
reductions. Only the original sparse equations are evaluated on the
long data. -/

namespace MSSC.Pivot

abbrev Choice (A : Type) := Basis × List A

variable {A : Type}

def insert (m : Nat) (f : A → Vec) (a : A) (s : Choice A) : Choice A :=
  let y := last m s.1 (f a)
  let ks := oddSlots m y
  if ks.isEmpty then s else ((ks.headD 0,y)::s.1,a::s.2)

def choose (m : Nat) (f : A → Vec) : List A → Choice A
  | [] => ([],[])
  | a::as => insert m f a (choose m f as)

def keep (m : Nat) (f : A → Vec) (l : List A) := (choose m f l).2

def SmallRows (m : Nat) (f : A → Vec) (as : List A) := ∀ a ∈ as, bounded m 8 (f a)
def Pass (m : Nat) (f : A → Vec) (x : Vec) (as : List A) := ∀ a ∈ as, dot m (f a) x = 0

structure Correct (m : Nat) (f : A → Vec) (as : List A) (s : Choice A) : Prop where
  rows : Good m s.1
  size : s.2.length = s.1.length
  sub : s.2 ⊆ as
  cert : ∀ x, Pass m f x s.2 → zeros m s.1 x ∧ Pass m f x as

variable {m : Nat} {a : A} {as : List A} {s : Choice A} {f : A → Vec} {x : Vec}

theorem Correct.more (h : Correct m f as s) (hv : bounded m 8 (f a)) :
    Correct m f (a::as) (insert m f a s) := by
  simp only [insert]
  split
  · rename_i e
    refine ⟨h.rows,h.size,fun _ ht => List.mem_cons_of_mem _ (h.sub ht),?_⟩
    intro x hx
    obtain ⟨hz,hp⟩ := h.cert x hx
    refine ⟨hz,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact redundant h.rows hv e hz
    · exact hp _ hr
  · rename_i e
    have k := slot_valid (Bool.eq_false_iff.mpr e)
    refine ⟨.push h.rows k.1 k.2 (h.rows.unique_clear _) (last_bound h.rows hv),
      by simp [h.size], List.cons_subset_cons _ h.sub,?_⟩
    intro x hx
    have ha := hx a (by simp)
    obtain ⟨hz,hp⟩ := h.cert x (fun u hu => hx u (List.mem_cons_of_mem _ hu))
    constructor
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact last_zero h.rows hz ha
      · exact hz _ hu
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ha
      · exact hp _ hu

theorem selector (h : SmallRows m f as) : Correct m f as (choose m f as) := by
  induction as with
  | nil => exact ⟨.empty,rfl,fun _ h => h,fun _ hx => ⟨by simp [choose,zeros],hx⟩⟩
  | cons a as ih =>
    exact (ih (fun _ hu => h _ (List.mem_cons_of_mem _ hu))).more (h a (by simp))

theorem tests (h : SmallRows m f as) (hx : Pass m f x (keep m f as)) : Pass m f x as :=
  ((selector h).cert x hx).2

theorem short (h : SmallRows m f as) : (keep m f as).length ≤ m :=
  Nat.le_trans (Nat.le_of_eq (selector h).size) (selector h).rows.length

end MSSC.Pivot
