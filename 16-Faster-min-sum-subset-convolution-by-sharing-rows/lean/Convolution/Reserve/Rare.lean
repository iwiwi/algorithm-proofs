module

public import Convolution.Reserve.Reach

@[expose] public section
set_option autoImplicit false

/-! For any profile with few cuts, enumerate it directly. Split into
two short lists by the ranks in the first half. Each pass takes a slice
of the first list and joins it to the entire second list. -/

namespace MSSC.Reserve

def together (z : Pair × Pair) : Pair := (z.1.1++z.2.1,z.1.2++z.2.2)

def fitsHalf (r : Profile) (u : Triple) :=
  decide (u.1 ≤ r.a) && decide (u.2.1 ≤ r.b) && decide (u.2.2 ≤ r.c) &&
  decide (u.1+u.2.1+u.2.2=r.n/2)

def halves (r : Profile) := (triples r.n).filter (fitsHalf r)
def firstRows (u : Triple) := colorings u.1 u.2.1 u.2.2
def lastRows (r : Profile) (u : Triple) := colorings (r.a-u.1) (r.b-u.2.1) (r.c-u.2.2)
def joined (r : Profile) (j : Nat) (u : Triple) :=
  (cross (share r.n j (firstRows u)) (lastRows r u)).map together
def direct (r : Profile) (j : Nat) := (halves r).flatMap (joined r j)

variable {r : Profile} {u : Triple} {j : Nat} {a b s : Mask}

theorem valid_half (hu : u ∈ halves r) :
    u.1 ≤ r.a ∧ u.2.1 ≤ r.b ∧ u.2.2 ≤ r.c ∧ u.1+u.2.1+u.2.2=r.n/2 := by
  have e := (List.mem_filter.mp hu).2
  simpa only [fitsHalf,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using e

theorem lengths (hu : u ∈ halves r) : 2*(u.1+u.2.1+u.2.2) ≤ r.n + 1 ∧
    2*(r.a-u.1+(r.b-u.2.1)+(r.c-u.2.2)) ≤ r.n+1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := valid_half hu
  have h : r.n=r.a+r.b+r.c := rfl
  omega

theorem joined_length (hr : light r) (hu : u ∈ halves r) (j : Nat) :
    (share r.n j (firstRows u)).length * (lastRows r u).length ≤ 3*passWork r.n := by
  obtain ⟨h₁,h₂,h₃,_⟩ := valid_half hu
  have g : (firstRows u).length * (lastRows r u).length ≤ passWork r.n * passes r.n := by
    apply Nat.le_trans (Nat.mul_le_mul (count_colors ..) (count_colors ..))
    apply Nat.le_trans (ways_join ..)
    rw [Nat.add_sub_of_le h₁,Nat.add_sub_of_le h₂,Nat.add_sub_of_le h₃]
    exact hr
  have b : (lastRows r u).length ≤ 2^1*2^r.n := count_short (lengths hu).2
  exact Nat.le_trans (joined_share g j) (by have := work_min r.n; omega)

theorem rows_good {z : Pair} (h : z ∈ direct r j) :
    Cut z.1 z.2 (cup z.1 z.2) := by
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨g,f⟩,hp,rfl⟩ := List.mem_map.mp h
  obtain ⟨hg,hf⟩ := mem_cross.mp hp
  have h₁ := (mem_rows.mp (member.mp (subset hg)).1).2
  have h₂ := (mem_rows.mp (member.mp hf).1).2
  have e := h₁.append h₂
  exact e.union_eq.symm ▸ e

theorem enumeration (hs : s.length=r.n) (hc : Cut a b s) (ha : pop a=r.a) (hb : pop b=r.b) :
    ∃ j < passes r.n, (a,b) ∈ direct r j := by
  let d := r.n/2
  let v := s.take d
  let z := s.drop d
  let u : Triple := (pop (a.take d),pop (b.take d),d-pop v)
  have l : v.length=d := by rw [show v=s.take d from rfl,List.length_take,hs,
    Nat.min_eq_left (Nat.div_le_self ..)]
  have e : z.length=r.n-d := by rw [show z=s.drop d from rfl,List.length_drop,hs]
  have hx := pop_halves a d
  have hy := pop_halves b d
  have h₁ : Cut (a.take d) (b.take d) v := hc.take d
  have h₂ : Cut (a.drop d) (b.drop d) z := hc.drop d
  have := pop_le v
  have := pop_le z
  have := h₁.ranks
  have := h₂.ranks
  have ht : r.n = r.a+r.b+r.c := rfl
  have hu : u ∈ halves r := by
    apply List.mem_filter.mpr
    have : d = r.n/2 := rfl
    constructor
    · simp only [triples_mem,u]; omega
    · simp only [fitsHalf,u,Bool.and_eq_true,decide_eq_true_eq]; omega
  have hf : (a.take d,b.take d) ∈ firstRows u :=
    member.mpr ⟨mem_rows.mpr ⟨by rw [h₁.union_eq];unfold u;dsimp;omega,h₁.union_eq.symm ▸ h₁⟩,rfl,rfl⟩
  have hg : (a.drop d,b.drop d) ∈ lastRows r u := by
    apply member.mpr
    refine ⟨mem_rows.mpr ⟨?_,h₂.union_eq.symm ▸ h₂⟩,?_,?_⟩
    · rw [h₂.union_eq]; unfold u; dsimp; omega
    · change pop (a.drop d) = r.a-pop (a.take d);omega
    · change pop (b.drop d) = r.b-pop (b.take d);omega
  obtain ⟨j,hj,he⟩ := assigned r.n hf
  exact ⟨j,hj,List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨(_, _),mem_cross.mpr ⟨he,hg⟩,
    by simp only [together,List.take_append_drop]⟩⟩⟩

end MSSC.Reserve
