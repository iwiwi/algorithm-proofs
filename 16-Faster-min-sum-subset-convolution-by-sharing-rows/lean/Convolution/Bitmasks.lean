module

public import Convolution.Arrays
public import Convolution.Indices

@[expose] public section
set_option autoImplicit false

namespace MSSC

/-- A flat array in order of increasing subset index. -/
def array (a : List Int) := Datum.store (a.map Datum.signed)

/-- Header with dimension and bit bound, followed by the two arrays. -/
def arrays (n b : Nat) (f g : List Int) :=
  Datum.pair (.num n) (.pair (.num b) (.pair (array f) (array g)))

/-- Entry S must be attained by some submask T and must be at most the
value of every candidate. Bitwise AND tests inclusion, and S - T
removes the bits of T. The lengths ensure all these indices are valid. -/
def Convolution (n : Nat) (f g h : List Int) : Prop :=
  h.length = 2^n ∧ ∀ S < 2^n,
    let value := fun T => f.getD T 0 + g.getD (S - T) 0
    (∃ T ≤ S, T &&& S = T ∧ h.getD S 0 = value T) ∧
    ∀ T ≤ S, T &&& S = T → h.getD S 0 ≤ value T

theorem Exact.lists {x : Input} {h : Table} (he : Exact x h) :
    Convolution x.n (encode x.n x.f) (encode x.n x.g) (encode x.n h) := by
  refine ⟨by simp [encode],?_⟩
  intro S hS
  obtain ⟨s,hs,rfl⟩ := index_surjective x.n S hS
  obtain ⟨⟨a,b,hc,hv⟩,hl⟩ := he.2 s hs
  dsimp only
  rw [get_encode h hs]
  constructor
  · have ha := hc.index_spec
    refine ⟨index a,by omega,ha.1,?_⟩
    rw [show index s - index a = index b by omega,get_encode x.f (hc.len.1.trans hs),
      get_encode x.g (hc.len.2.trans hs)]
    exact hv
  · intro T ht hm
    obtain ⟨u,hu,rfl⟩ := index_surjective x.n T (Nat.lt_of_le_of_lt ht hS)
    obtain ⟨v,hc⟩ := cut_of_and (hu.trans hs.symm) hm
    have hv := hc.index_spec.2
    rw [show index s - index u = index v by omega,get_encode x.f hu,
      get_encode x.g (hc.len.2.trans hs)]
    exact hl _ _ hc

theorem array_injective {a b : List Int} (h : array a = array b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b
    · rfl
    · contradiction
  | cons v a ih =>
    cases b with
    | nil => contradiction
    | cons w b =>
      simp only [array,List.map_cons,Datum.store,Datum.cons.injEq,Datum.signed.injEq] at h
      rw [h.1,ih h.2]

theorem Input.list_model (n b : Nat) (f g : List Int) (hf : f.length = 2^n) (hg : g.length = 2^n)
    (fu : ∀ v ∈ f, Int.natAbs v < 2^b) (gu : ∀ v ∈ g, Int.natAbs v < 2^b) :
    ∃ x : Input, x.n = n ∧ x.b = b ∧ encode x.n x.f = f ∧ encode x.n x.g = g := by
  obtain ⟨x,hn,hb,eq⟩ := covers n b f g hf hg fu gu
  change MSSC.arrays x.n x.b (encode x.n x.f) (encode x.n x.g) = MSSC.arrays n b f g at eq
  simp only [MSSC.arrays,Datum.pair.injEq] at eq
  exact ⟨x,hn,hb,array_injective eq.2.2.1,array_injective eq.2.2.2⟩

end MSSC
