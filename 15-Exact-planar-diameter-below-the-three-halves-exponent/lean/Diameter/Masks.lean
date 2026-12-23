module

public import Diameter.Stars
public import Diameter.Layer

@[expose] public section

/-!
# Masks on bounded face lists

An excluded dart belongs to a primal tree edge. A change of such
an exclusion can force only its own face to be passed down. There
is no scan over all versions of a face.
-/

namespace Diameter.Masks

open Cluster Climb TimeLine

variable {D F : Type} {K : D → Nat} {k l r i : Nat} {ds : List D}
  {xs : List (Row D F)} {p q : D → Bool} {jobs : List (Span D)}

def mark (K : D → Nat) : List D → Meter (Trie Bool)
  | [] => ⟨.empty,1⟩
  | d::ds => (mark K ds).next (fun T => T.put (K d) true)

def bit (K : D → Nat) (ds : List D) (d : D) := ((mark K ds).out.key (K d)).out

theorem mark_fee (key : Keys K k) (ds : List D) :
    (mark K ds).work ≤ 1+ds.length*(k+2) := by
  induction ds with
  | nil => simp [mark]
  | cons d ds ih =>
    have := (mark K ds).out.put_cost true (key.size d)
    rw [mark,Meter.next_work,List.length_cons,Nat.succ_mul ds.length]
    omega

theorem bit_iff (key : Keys K k) (ds : List D) (d : D) : bit K ds d ↔ d ∈ ds := by
  unfold bit
  induction ds with
  | nil =>
    rw [mark,Trie.key_empty]
    change false = true ↔ _
    simp
  | cons e ds ih =>
    rw [mark,Meter.next_out,Trie.key_put,List.mem_cons]
    split
    next eq => simp [key.one _ _ eq]
    next ne =>
      have diff : d ≠ e := fun h => ne (congrArg K h)
      simp [diff,ih]

def mask (p : D → Bool) (x : Row D F) : Row D F :=
  ⟨x.rim.filter (fun d => !p d),x.plan⟩

def touched (p : D → Bool) (x : Row D F) := x.rim.any p

def held (p : D → Bool) (xs : List (Row D F)) := xs.filter (fun x => !touched p x)

def passed (p : D → Bool) (xs : List (Row D F)) := xs.filter (touched p)

theorem masked (q p : D → Bool) (x : Row D F) :
    mask q (mask p x) = mask (fun d => p d || q d) x := by
  simp [mask,List.filter_filter,Bool.and_comm]

theorem masked_perm (p q : D → Bool) (l : ∀ d, p d = q d) (xs : List (Row D F)) :
    (xs.map (mask p)).Perm (xs.map (mask q)) := by rw [funext l]

theorem masked_darts (p : D → Bool) (xs : List (Row D F)) :
    (darts (xs.map (mask p))).Sublist (darts xs) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [List.map_cons,darts_cons,darts_cons]
    exact List.Sublist.append List.filter_sublist ih

theorem filtered_darts {ys : List (Row D F)} (e : ys.Sublist xs) :
    (darts ys).Sublist (darts xs) := by
  induction e with
  | slnil => exact .slnil
  | cons x _ ih =>
    rw [darts_cons]
    exact ih.trans (List.sublist_append_right ..)
  | cons_cons x _ ih =>
    rw [darts_cons,darts_cons]
    exact List.Sublist.append (List.Sublist.refl _) ih

def Small (xs : List (Row D F)) := Bounded xs ∧ (darts xs).Nodup

theorem Small.mask (u : Small xs) (p : D → Bool) : Small (xs.map (mask p)) := by
  refine ⟨?_,u.2.sublist (masked_darts p xs)⟩
  intro y m
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  exact Nat.le_trans (List.length_filter_le _ _) (u.1 _ h)

theorem Small.pass (u : Small xs) (p : D → Bool) : Small (passed p xs) :=
  ⟨fun _ m => u.1 _ (List.mem_filter.mp m).1,
    u.2.sublist (filtered_darts List.filter_sublist)⟩

theorem partition (p : D → Bool) (xs : List (Row D F)) :
    (held p xs ++ passed p xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    by_cases h : touched p x
    · simp only [held,passed,List.filter_cons,h,↓reduceIte,Bool.not_true,
        Bool.false_eq_true] at *
      exact List.perm_middle.trans (.cons _ ih)
    simpa [held,passed,h] using List.Perm.cons x ih

theorem charge (key : Keys K k) (u : Small xs) (ds : List D) :
    (passed (bit K ds) xs).length ≤ ds.length := by
  have nonempty : ∀ x ∈ passed (bit K ds) xs, (mask (fun d => !bit K ds d) x).rim ≠ [] := by
    intro x m
    obtain ⟨d,h,b⟩ := List.any_eq_true.mp (List.mem_filter.mp m).2
    exact List.ne_nil_of_mem (a:=d) (List.mem_filter.mpr ⟨h,by simp [b]⟩)
  let a := (passed (bit K ds) xs).map (mask (fun d => !bit K ds d))
  have lo : a.length ≤ (darts a).length := by
    refine (lower ?_).1
    intro x m
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
    exact nonempty y h
  have sub : darts a ⊆ ds := by
    intro d m
    obtain ⟨x,h,p⟩ := mem_darts.mp m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    exact (bit_iff key ds d).mp (by simpa [mask] using (List.mem_filter.mp p).2)
  have nd : (darts a).Nodup := ((u.pass _).mask _).2
  rw [show a.length = (passed (bit K ds) xs).length from List.length_map _] at lo
  exact Nat.le_trans lo (nd.length_le_of_subset sub)

end Diameter.Masks
