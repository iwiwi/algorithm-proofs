module

public import Convolution.Pivot.Packing

@[expose] public section
set_option autoImplicit false

/-! New rows are pushed onto the front. Clearing starts with the
oldest pivot. Its coefficient is tested only modulo two. -/

namespace MSSC.Pivot

def clean (b : Basis) (v : Vec) :=
  ∀ r ∈ b, v r.1 % 2 = 0

inductive Good (m : Nat) : Basis → Prop
  | empty : Good m []
  | push {b : Basis} {p : Nat} {r : Vec}
      (old : Good m b) (place : p < m) (odd : r p % 2 ≠ 0)
      (fresh : clean b r) (size : bounded m (2*limit b.length) r) :
      Good m ((p,r)::b)

def reduce (p : Nat) (r v : Vec) : Vec :=
  if v p % 2 = 0 then v else fun i => v i - r i

def clear (v : Vec) : Basis → Vec
  | [] => v
  | (p,r)::b => reduce p r (clear v b)

variable {m i p : Nat} {r v : Vec} {b : Basis}

theorem fresh_key (ho : r p % 2 ≠ 0) (he : clean b r) :
    ∀ t ∈ b, t.1 ≠ p := by
  intro t ht e
  exact ho (e ▸ he t ht)

theorem limit_step (n : Nat) : limit (n+1) = 4*limit n := by
  rw [limit,limit,Nat.mul_add,Nat.pow_add]
  omega

theorem limit_mono {i j : Nat} (h : i ≤ j) : limit i ≤ limit j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h))

namespace Good

theorem positions (h : Good m b) : ∀ t ∈ b, t.1 < m := by
  induction h with
  | empty => simp
  | push _ hp _ _ _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact hp
    · exact ih t ht

theorem distinct (h : Good m b) : (b.map Prod.fst).Nodup := by
  induction h with
  | empty => simp
  | push _ _ ho he _ ih =>
    rw [List.map_cons,List.nodup_cons]
    exact ⟨fun q => by
      obtain ⟨t,ht,e⟩ := List.mem_map.mp q
      exact fresh_key ho he t ht e,ih⟩

theorem length (h : Good m b) : b.length ≤ m := by
  have hs : b.map Prod.fst ⊆ List.range m := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact List.mem_range.mpr (h.positions _ ht)
  simpa using h.distinct.length_le_of_subset hs

theorem total_size (h : Good m b) (hi : i < m) : 8 + price b i ≤ limit b.length := by
  induction h with
  | empty => simp [limit,price]
  | push _ _ _ _ hs ih =>
    have hw := hs i hi
    rw [List.length_cons,limit_step]
    simp only [price,mass_cons] at *
    omega

theorem entries (h : Good m b) : ∀ t ∈ b, bounded m (limit m) t.2 := by
  intro t ht j hj
  have hu := Nat.le_trans (h.total_size hj) (limit_mono h.length)
  have hb : (t.2 j).natAbs ≤ price b j := mass_mem_le ht (fun u => (u.2 j).natAbs)
  omega

theorem unique_clear (h : Good m b) (v : Vec) : clean b (clear v b) := by
  induction h with
  | empty => simp [clean]
  | @push b p r _ _ ho he _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · by_cases e : clear v b p % 2 = 0 <;> simp only [clear,reduce,e,↓reduceIte] <;> omega
    · have h₁ := he t ht
      have h₂ := ih t ht
      by_cases e : clear v b p % 2 = 0 <;> simp only [clear,reduce,e,↓reduceIte] <;> omega

end Good

theorem clear_bound (v : Vec) (b : Basis) (i : Nat) :
    (clear v b i).natAbs ≤ (v i).natAbs + price b i := by
  induction b with
  | nil => simp [clear,price]
  | cons t b ih =>
    obtain ⟨p,r⟩ := t
    have h := Int.natAbs_sub_le (clear v b i) (r i)
    by_cases e : clear v b p % 2 = 0 <;> simp only [clear,reduce,price,mass_cons,e,↓reduceIte] at * <;> omega

theorem tail_lin (h : ∀ t ∈ b, t.1 ≠ p) (c : Vec) (a : Int) (i : Nat) :
    lin ((p,r)::b) (fun j => if j = p then a else c j) i =
      a * r i + lin b c i := by
  simp only [lin,total_cons,↓reduceIte]
  exact congrArg (a * r i + ·) (total_congr fun t ht => by rw [ite_eq_right (h _ ht)])

theorem Good.removed (h : Good m b) (v : Vec) :
    liftable m b v 1 (clear v b) := by
  induction h with
  | empty => exact liftable.ident m [] v
  | @push b p r _ _ ho he _ ih =>
    obtain ⟨c,hc⟩ := ih
    have f := fresh_key ho he
    by_cases hv : clear v b p % 2 = 0
    · refine ⟨fun j => if j = p then 0 else c j,fun i hi => ?_⟩
      rw [tail_lin f,clear,reduce,ite_eq_left hv,Int.zero_mul,Int.zero_add]
      exact hc _ hi
    · refine ⟨fun j => if j = p then 1 else c j,fun i hi => ?_⟩
      rw [tail_lin f,clear,reduce,ite_eq_right hv]
      have := hc i hi
      omega

end MSSC.Pivot
