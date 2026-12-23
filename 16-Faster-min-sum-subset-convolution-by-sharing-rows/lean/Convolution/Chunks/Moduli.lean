module

public import Convolution.Chunks.Load

@[expose] public section
set_option autoImplicit false

/-! One product of moduli protects all three tests for every tag.
The statement is pointwise in the cut, even when the tags repeat. -/

namespace MSSC.Chunks

def Short (r : Data) (w : Nat) : Prop :=
  (∀ a, (r.a a).natAbs ≤ 2^w ∧ (r.b a).natAbs ≤ 2^w ∧ (r.c a).natAbs ≤ 2^w) ∧
  ∀ t ∈ r.tags, t.natAbs ≤ 2^w

def guards : List Int := [-1,0,1]
def Data.jobs (r : Data) := cross r.tags guards

def Data.factors (r : Data) (n w : Nat) :=
  r.jobs.map fun p => Wide.chosen (r.ask n w p.1 p.2)

def Data.lock (r : Data) (n w : Nat) := (r.factors n w).prod

variable {r : Data} {n w : Nat} {s a b : Mask} {c t : Int}

theorem guard_iff : c ∈ guards ↔ near c := by simp [guards,near]; omega

theorem Short.ask (h : Short r w) (ht : t ∈ r.tags) (hc : near c) (n : Nat) :
    (r.ask n w t c).bounded := by
  intro a
  obtain ⟨ha,hb,hd⟩ := h.1 a
  have := h.2 t ht
  have := Int.natAbs_add_le (r.c a) t
  have := Int.natAbs_add_le (r.c a + t) c
  have := Nat.two_pow_pos w
  unfold near at hc
  simp only [Data.ask,support,Nat.pow_add,show 2^3=8 from rfl]
  split <;> omega

theorem Data.positive (r : Data) (n w : Nat) : 0 < r.lock n w := by
  suffices h : ∀ l : List Nat, (∀ m ∈ l, 0 < m) → 0 < l.prod from
    h _ fun m hm => by
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hm
      exact (Wide.safe _ _).1
  intro l
  induction l with
  | nil => simp
  | cons m l ih =>
    intro h
    exact Nat.mul_pos (h _ (List.mem_cons_self ..)) (ih fun _ he => h _ (List.mem_cons_of_mem _ he))

theorem Data.divisor (ht : t ∈ r.tags) (hc : near c) (n w : Nat) :
    (Wide.chosen (r.ask n w t c):Int) ∣ (r.lock n w:Int) := by
  have hm : Wide.chosen (r.ask n w t c) ∈ r.factors n w :=
    List.mem_map.mpr ⟨(t,c),mem_cross.mpr ⟨ht,guard_iff.mpr hc⟩,rfl⟩
  obtain ⟨l,u,e⟩ := List.append_of_mem hm
  apply Int.natCast_dvd_natCast.mpr
  rw [Data.lock,e,List.prod_append,List.prod_cons]
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _

theorem Short.certify (h : Short r w) (hs : s ∈ cube n) (hcut : Cut a b s)
    (ht : t ∈ r.tags) (hc : near c)
    (hv : (r.lock n w:Int) ∣ r.a a + r.b b - (r.c s + t + c)) :
    r.a a + r.b b = r.c s + t + c := by
  have e := Int.dvd_trans (Data.divisor ht hc n w) hv
  have z := Wide.individual (h.ask ht hc n) hs hcut
  simp only [Data.ask,support_on _ hs] at z
  exact z e

end MSSC.Chunks
