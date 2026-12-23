module

public import Convolution.Transform.Size

@[expose] public section
set_option autoImplicit false

/-! Data and bounds for the actual recursion. For small lengths the
direct rule applies. Every other node constructs the two spectra and
makes one recursive call per frequency. -/

namespace MSSC.Shifts

theorem spectrum_bound {h l s u : Nat} {f : Nat → Int}
    (hf : ∀ t, (f t).natAbs ≤ u) (p : Nat × Nat) :
    (spectrum h l s f p).natAbs ≤ h*u := by
  apply array_bound _ p
  intro k _ z _
  apply transform_bound
  intro i _ t
  apply array_bound _
  intro a _ b _
  unfold block
  split
  · exact hf _
  · exact Nat.zero_le _

structure Plan where
  cap : Nat
  p : Nat
  f : Nat → Int
  g : Nat → Int
  depth : p ≤ cap
  left : ∀ t, (f t).natAbs ≤ limit cap p
  right : ∀ t, (g t).natAbs ≤ limit cap p

namespace Plan
variable (a : Plan)

def data := (a.p,a.f,a.g)
def answer := cyclic (2^a.p) a.f a.g
def bill := units a.p
def split := decide (6 ≤ a.p)
def x := spectrum (height a.p) (length a.p) (stride a.p) a.f
def y := spectrum (height a.p) (length a.p) (stride a.p) a.g
def value := frequency (height a.p) (length a.p) (stride a.p) a.f a.g
def result := rebuild (height a.p) (length a.p) (stride a.p) a.f a.g

def child (j : Nat) : Plan :=
  if h : 6 ≤ a.p then
    ⟨a.cap,next a.p,line a.x j,line a.y j,
      Nat.le_trans (Nat.le_of_lt (shorter _ h)) a.depth,
      fun t => Nat.le_trans (spectrum_bound a.left (j,t)) (expand_limit h a.depth),
      fun t => Nat.le_trans (spectrum_bound a.right (j,t)) (expand_limit h a.depth)⟩
  else a

def calls := if a.split then (List.range (height a.p)).map a.child else []

theorem cap_child (j : Nat) : (a.child j).cap = a.cap := by
  unfold child; split <;> rfl

theorem step {z : Plan} (hz : z ∈ a.calls) : z.cap = a.cap ∧ z.p < a.p := by
  unfold calls split at hz
  split at hz
  · rename_i e
    have h := of_decide_eq_true e
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨a.cap_child _,by rw [child,dite_eq_left h]; exact shorter _ h⟩
  · contradiction

theorem children : mass a.calls bill ≤ a.bill := by
  unfold calls split
  split
  · rename_i e
    have h := of_decide_eq_true e
    simp only [mass_map,child,h,↓reduceDIte,bill,mass_const,List.length_range]
    exact level _ h
  · simp

theorem get_answer (h : 6 ≤ a.p) (j : Nat) : (a.child j).answer = a.value j := by
  simp only [answer,child,h,↓reduceDIte]
  change cyclic (width a.p) (line a.x j) (line a.y j) = _
  rw [width_eq]; rfl

theorem delivered (h : 6 ≤ a.p) :
    a.calls.map answer = (List.range (height a.p)).map a.value := by
  simp only [calls,split,decide_eq_true h,↓reduceIte,List.map_map,Function.comp_def,get_answer _ h]

theorem correct : decode (height a.p) (length a.p) a.result = a.answer := by
  have e := decode_rebuild (high a.p) (length a.p) (stride a.p)
    ((stride_eq _).trans (width_eq _)) a.f a.g
  rw [show 2^high a.p*length a.p = 2^a.p from dims _] at e
  exact e

end Plan
end MSSC.Shifts
