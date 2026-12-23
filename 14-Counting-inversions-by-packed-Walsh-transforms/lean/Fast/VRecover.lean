module

public import Fast.VCounts

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

/-- Phase of a rotating counter. It wraps when the old count is r modulo d. -/
def phase (d r n : ℕ) := (n % d + if r < n%d then 0 else d) - (r+1)

variable {d r n u b x y c : ℕ} {xs : List ℕ}

theorem phase_le (hr : r < d) (n : ℕ) : phase d r n ≤ d-1 := by
  have := Nat.mod_lt n (by omega : 0 < d)
  unfold phase
  split_ifs <;> omega

theorem phase_step (hr : r < d) (n : ℕ) :
    phase d r (n+1) + (if n%d=r then d else 0) = phase d r n + 1 := by
  have h := Nat.mod_lt n (by omega : 0 < d)
  have e : (n+1)%d = if n%d+1=d then 0 else n%d+1 := by
    rw [← Nat.mod_add_mod]
    split
    · rename_i hh
      rw [hh,Nat.mod_self]
    exact Nat.mod_eq_of_lt (by omega)
  unfold phase
  rw [e]
  split_ifs <;> omega

def lag (xs : List ℕ) (b d u : ℕ) :=
  total d fun j => if u%d < j then phase d (u%d) (seen xs b (u/d*d+j)) else 0

theorem lag_lt (hd : 0 < d) (xs : List ℕ) (b u : ℕ) : lag xs b d u < d*d := by
  have e : lag xs b d u ≤ total d (fun _ => d-1) := by
    apply total_mono
    intro j _
    split
    · exact phase_le (Nat.mod_lt _ hd) _
    omega
  rw [total_const] at e
  exact e.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hd)

def slot (xs : List ℕ) (b d y : ℕ) := seen xs b (y/b) % d
def target (xs : List ℕ) (b d y : ℕ) := y/b/d*d + slot xs b d y
def delta (xs : List ℕ) (b d u y : ℕ) :=
  if slot xs b d y < y/b%d ∧ target xs b d y = u then d else 0

theorem same_key (hd : 0 < d) (hr : r < d) :
    n/d*d+r=u ↔ u/d=n/d ∧ u%d=r := by
  constructor
  · rintro rfl
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt hr,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr,zero_add]
    exact ⟨rfl,rfl⟩
  rintro ⟨h,k⟩
  rw [← h,← k,Nat.mul_comm,Nat.div_add_mod]

theorem lag_step (hd : 0 < d) (xs : List ℕ) (b u y : ℕ) :
    lag (xs ++ [y]) b d u + delta xs b d u y =
      lag xs b d u + (if u/d=y/b/d ∧ u%d<y/b%d then 1 else 0) := by
  have ht : target xs b d y = u ↔ u/d=y/b/d ∧ u%d=slot xs b d y :=
    same_key hd (Nat.mod_lt _ hd)
  unfold lag
  rw [← total_one (Nat.mod_lt (y/b) hd) (delta xs b d u y),
    ← total_one (Nat.mod_lt (y/b) hd) (if u/d=y/b/d ∧ u%d<y/b%d then 1 else 0),
    ← total_add,← total_add]
  apply total_congr
  intro j hj
  rw [seen_append]
  have ek : y/b=u/d*d+j ↔ y/b/d=u/d ∧ y/b%d=j :=
    eq_comm.trans (same_key hd hj)
  by_cases h : y/b=u/d*d+j
  · obtain ⟨hq,hj'⟩ := ek.mp h
    rw [ite_eq_left h,ite_eq_left hj',ite_eq_left hj']
    rw [← h]
    have hh := phase_step (Nat.mod_lt u hd) (seen xs b (y/b))
    simp only [delta,ht,slot,hj']
    split_ifs at * <;> omega
  rw [ite_eq_right h,add_zero]
  by_cases e : y/b%d=j
  · have hh : u/d≠y/b/d := by omega
    simp [e,delta,ht,hh]
  simp [e]

def Accurate (xs : List ℕ) (b d u g : ℕ) :=
  g + lag xs b d u = piece xs b d u + lag [] b d u

theorem accurate_zero (b d u : ℕ) : Accurate [] b d u 0 := by
  simp [Accurate,piece]

theorem Accurate.step {g : ℕ} (h : Accurate xs b d u g) (hd : 0 < d) (y : ℕ) :
    Accurate (xs++[y]) b d u (g+delta xs b d u y) := by
  have e := lag_step hd xs b u y
  unfold Accurate at *
  rw [piece_append]
  omega

theorem Accurate.bound {g : ℕ} (h : Accurate xs b d u g) (hd : 0 < d) :
    g ≤ xs.length+d*d := by
  have hp : piece xs b d u ≤ xs.length := List.countP_le_length
  have := lag_lt hd [] b u
  unfold Accurate at h
  omega

def recover (d c g v : ℕ) := g+d*d - ((g+d*d+c-v)%c)

theorem Accurate.recover {g : ℕ} (h : Accurate xs b d u g) (hd : 0 < d)
    (hc : 2*(d*d) ≤ c) :
    Vec.recover d c g (piece xs b d u%c) = piece xs b d u := by
  have := lag_lt hd [] b u
  have := lag_lt hd xs b u
  unfold Accurate at h
  let f := piece xs b d u
  let a := g+d*d-f
  have ha : a<c := by unfold a f; omega
  have e : g+d*d+c-f%c = a+(f/c+1)*c := by
    have hf : g+d*d=a+f := by unfold a f; omega
    have hq := Nat.div_add_mod f c
    rw [hf,Nat.succ_mul,mul_comm (f/c)]
    omega
  change g+d*d - ((g+d*d+c-f%c)%c) = f
  rw [e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]
  unfold a f
  omega

end Fast.Vec
