module

public import Convolution.Chunks.Witness

@[expose] public section
set_option autoImplicit false

/-! A deterministic sample for one row. The j-th occurrence is paired
with the j-th prime in a cyclic list, even for repeated entries. -/

namespace MSSC.Heavy
variable {A : Type} {l : List A} {w : Nat}

def size (w : Nat) := 64*(w+5)
def keys (w : Nat) := Wide.pool (size w)

theorem enough (w : Nat) : 128*(w+5) ≤ (keys w).length := by
  apply Nat.le_trans _ (Wide.pool_size (size w))
  unfold size; omega

theorem positive (w : Nat) : 0 < (keys w).length := Wide.pool_pos _

theorem nodup (w : Nat) : (keys w).Nodup := primes_nodup _

theorem prime {p : Nat} (h : p ∈ keys w) : Prime p := (mem_primes.mp h).2

def cycles (w n : Nat) := n / (keys w).length + 1

def tape (w n : Nat) :=
  (List.range (cycles w n)).flatMap fun _ => keys w

theorem tape_length (w n : Nat) : (tape w n).length = cycles w n * (keys w).length := by
  rw [tape,length_bind,mass_const,List.length_range]

theorem tape_bounds (w n : Nat) : n ≤ (tape w n).length ∧
    (tape w n).length ≤ n + (keys w).length := by
  rw [tape_length,cycles,Nat.add_mul,Nat.one_mul]
  have h := Nat.div_add_mod n (keys w).length
  have e := Nat.mod_lt n (positive w)
  rw [Nat.mul_comm] at h
  omega

def sample (w : Nat) (l : List A) := l.zip (tape w l.length)

theorem sample_first (w : Nat) (l : List A) : (sample w l).map Prod.fst = l := by
  exact List.map_fst_zip (tape_bounds _ _).1

theorem sample_length (w : Nat) (l : List A) : (sample w l).length = l.length := by
  rw [sample,List.length_zip,Nat.min_eq_left (tape_bounds _ _).1]

theorem sample_key {z : A × Nat} (h : z ∈ sample w l) : z.2 ∈ keys w := by
  obtain ⟨_,_,he⟩ := List.mem_flatMap.mp (List.of_mem_zip h).2
  exact he

theorem sample_mass (w : Nat) (l : List A) (f : A → Nat) :
    mass (sample w l) (fun z => f z.1) = mass l f := by
  rw [← mass_map _ Prod.fst,sample_first]

theorem subsample (l : List A) (r : List Nat) (f : Nat → Nat) :
    mass (l.zip r) (fun z => f z.2) ≤ mass r f := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    cases r with
    | nil => simp
    | cons b r =>
      rw [List.zip_cons_cons,mass_cons,mass_cons]
      exact Nat.add_le_add_left (ih r) _

theorem sample_upper (w : Nat) (l : List A) (f : Nat → Nat) :
    mass (sample w l) (fun z => f z.2) ≤ cycles w l.length * mass (keys w) f := by
  apply Nat.le_trans (subsample ..)
  rw [tape,mass_flatMap,mass_const,List.length_range]
  exact Nat.le_refl _

theorem spread {N : Nat} (h : (keys w).length ≤ N) :
    cycles w N * (w+5) * 64 ≤ N := by
  have hm := Nat.mul_le_mul_left (cycles w N) (enough w)
  rw [← tape_length] at hm
  have e := Nat.le_trans hm (tape_bounds w N).2
  rw [Nat.mul_left_comm] at e
  omega

end MSSC.Heavy
