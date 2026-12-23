module

public import Fast.AllBatches

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

/-- p rows of b*d records partition the padded permutation. -/
structure Grid (a : Inv.Scale) (b d p : ℕ) : Prop where
  bp : 0 < b
  dp : 0 < d
  pp : 0 < p
  cover : p*(b*d)=a.N

/-- All rows have the same physical packing mode. -/
def Lines (w B : ℕ) (m : Heap) (xs : List ℕ) (b d p : ℕ) :=
  ∀ j, j < p → Holds (2^w) B (m 3) (place j (b*d)) (row xs b d j)

def charge (xs : List ℕ) (b d k j : ℕ) :=
  count (classify d (row xs b (d*k) j))
def toll (xs : List ℕ) (b d k p : ℕ) := total p (charge xs b d k)

variable {a : Inv.Scale} {q : Modulus} {m : Heap}
  {b d p k i j : ℕ} {xs : List ℕ}

theorem total_cat (p k : ℕ) (f : ℕ → ℕ) :
    total (p+k) f = total p f + total k (fun i => f (p+i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,total_succ,ih,total_succ k,add_assoc]

theorem total_refine (p k : ℕ) (f : ℕ → ℕ) :
    total (p*k) f = total p (fun j => total k (fun i => f (j*k+i))) := by
  induction p with
  | zero => simp
  | succ p ih => rw [Nat.succ_mul,total_cat,ih,total_succ]

theorem minor (xs : List ℕ) (b d j : ℕ) (hi : i < k) :
    bucket (row xs b (d*k) j) d i = row xs b d (j*k+i) := by
  let v := quotients xs b
  change bucket (bucket v (d*k) j) d i = bucket v d (j*k+i)
  unfold bucket
  rw [List.filter_map,List.filter_filter,List.map_map]
  have he : v.filter (fun x => (x%(d*k)/d == i) && (x/(d*k) == j)) =
      v.filter (fun x => x/d == j*k+i) := by
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,beq_iff_eq,Nat.mod_mul_right_div_self,
      ← Nat.div_div_eq_div_mul]
    constructor
    · rintro ⟨h1,h2⟩
      rw [← h1,← h2,Nat.mul_comm,Nat.div_add_mod]
    intro h
    rw [h,Nat.add_comm,Nat.mul_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hi,zero_add]
    exact ⟨rfl,rfl⟩
  simp only [Function.comp_def,he,Nat.mod_mul_right_mod]

theorem digit_valid (xs : List ℕ) (b j : ℕ) (hd : 0 < d) (hk : 0 < k)
    (x : ℕ) (hx : x ∈ row xs b (d*k) j) : x/d < k := by
  rw [Nat.div_lt_iff_lt_mul hd,mul_comm]
  exact row_lt (Nat.mul_pos hd hk) hx

theorem pending_refine (xs : List ℕ) (b p : ℕ) (hd : 0 < d) (hk : 0 < k) :
    pending xs b (d*k) p = toll xs b d k p + pending xs b d (p*k) := by
  unfold pending toll
  rw [total_refine,← total_add]
  apply total_congr
  intro j _
  rw [count_split _ (digit_valid xs b j hd hk)]
  congr 1
  exact total_congr (fun i hi => congrArg count (minor xs b d j hi))

namespace Grid
variable (g : Grid a b d p)
include g

theorem sp : 0 < b*d := Nat.mul_pos g.bp g.dp
theorem size : b*d ≤ a.N := g.cover ▸ Nat.le_mul_of_pos_left _ g.pp
theorem bn : b ≤ a.N := (Nat.le_mul_of_pos_right _ g.dp).trans g.size
theorem dn : d ≤ a.N := (Nat.le_mul_of_pos_left _ g.bp).trans g.size
theorem pn : p ≤ a.N := g.cover ▸ Nat.le_mul_of_pos_right _ g.sp
theorem endAt (hj : j < p) : (j+1)*(b*d) ≤ a.N :=
  (Nat.mul_le_mul_right _ hj).trans g.cover.le
theorem zone : Zone a 0 (b*d) p := ⟨g.sp,g.pp,by simp [place,g.cover]⟩
theorem length (hx : xs.Perm (List.range a.N)) (hj : j < p) :
    (row xs b d j).length=b*d := row_length hx g.sp (g.endAt hj)
theorem prefixLength (hx : xs.Perm (List.range a.N)) (hj : j < p) (i : ℕ) :
    (row (xs.take i) b d j).length ≤ b*d := by
  have h := g.length hx hj
  have e := row_append (xs.take i) (xs.drop i) b d j
  rw [List.take_append_drop] at e
  rw [e,List.length_append] at h
  omega
theorem index {x : ℕ} (hx : x < a.N) : x/(b*d) < p :=
  (Nat.div_lt_iff_lt_mul g.sp).mpr (g.cover.symm ▸ hx)
theorem bounded (hx : xs.Perm (List.range a.N)) : pending xs b d p ≤ a.N*a.N := by
  have e := pending_eq hx g.bp g.dp g.cover
  have := quotients_le hx b
  omega

end Grid

theorem Grid.next (g : Grid a b (d*k) p) : Grid a b d (p*k) := by
  have hd := Nat.pos_of_mul_pos_right g.dp
  have hk := Nat.pos_of_mul_pos_left g.dp
  exact ⟨g.bp,hd,Nat.mul_pos g.pp hk,by rw [← g.cover]; ring⟩

theorem major_index (hj : j < p) (hi : i < k) : j*k+i < p*k := by
  have := Nat.mul_le_mul_right k hj
  rw [Nat.succ_mul] at this
  omega

theorem major_place (b d k i j : ℕ) :
    loc (place j (b*(d*k))) (b*d) i = place (j*k+i) (b*d) := by unfold loc place; ring

theorem major_end (b d k j : ℕ) :
    loc (place j (b*(d*k))) (b*d) k = place (j+1) (b*(d*k)) := by unfold loc place; ring

theorem Grid.parent (g : Grid a b (d*k) p) (hx : xs.Perm (List.range a.N)) (hj : j < p)
    (hm : q.M ∣ b) (hk : k ≤ q.s) (hw : d*k ≤ q.R) :
    Parent a q (place j (b*(d*k))) (b*d) k d (row xs b (d*k) j) := by
  have h := g.dp
  have hh := Nat.pos_of_mul_pos_left h
  refine ⟨⟨g.next.sp,hh,?_⟩,hk,g.next.dp,hw,dvd_mul_of_dvd_left hm _,
    (g.length hx hj).trans (by ring),fun _ e => row_lt g.dp e,?_⟩
  · change loc _ _ _ ≤ _
    rw [major_end,place]
    exact Nat.mul_le_mul_left _ (g.endAt hj)
  intro i hi
  rw [minor _ _ _ _ hi]
  exact g.next.length hx (major_index hj hi)

end Fast.Tab
