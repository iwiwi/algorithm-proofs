module

public import Convolution.Lists
public import Convolution.Problem

@[expose] public section
set_option autoImplicit false

/-! Membership vectors, exact cuts and their enumeration. -/

namespace MSSC

def cube (d : Nat) : List Mask := draws [false,true] d
def pop (s : Mask) := (s.filter id).length
def cup (a b : Mask) : Mask := a.zipWith (· || ·) b

@[simp] theorem length_cube (d : Nat) : (cube d).length = 2^d := by simp [cube]
@[simp] theorem mem_cube {d : Nat} {a : Mask} : a ∈ cube d ↔ a.length = d := by
  simp [cube,mem_draws]
theorem nodup_cube (d : Nat) : (cube d).Nodup := nodup_draws (by simp) d
theorem cube_succ (d : Nat) :
    cube (d+1) = (cube d).map (false :: ·) ++ (cube d).map (true :: ·) := by
  simp [cube,draws]
@[simp] theorem pop_nil : pop [] = 0 := rfl
@[simp] theorem pop_f (s : Mask) : pop (false :: s) = pop s := rfl
@[simp] theorem pop_t (s : Mask) : pop (true :: s) = pop s + 1 := rfl
theorem pop_le (s : Mask) : pop s ≤ s.length := List.length_filter_le _ _
@[simp] theorem pop_append (a b : Mask) : pop (a++b) = pop a + pop b := by simp [pop]
@[simp] theorem cup_cons (x y : Bool) (a b : Mask) :
    cup (x::a) (y::b) = (x||y) :: cup a b := rfl
@[simp] theorem cup_length (a b : Mask) : (cup a b).length = min a.length b.length :=
  List.length_zipWith

namespace Cut

variable {a b s a' b' s' : Mask}

theorem len (h : Cut a b s) : a.length = s.length ∧ b.length = s.length := by
  induction h <;> simp_all
theorem union_eq (h : Cut a b s) : cup a b = s := by
  induction h <;> simp_all [cup]
theorem ranks (h : Cut a b s) : pop a + pop b = pop s := by
  induction h <;> simp_all <;> omega
theorem append (h : Cut a b s) (h' : Cut a' b' s') : Cut (a++a') (b++b') (s++s') := by
  induction h with
  | nil => exact h'
  | outside _ ih => exact .outside ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
theorem take (h : Cut a b s) (n : Nat) : Cut (a.take n) (b.take n) (s.take n) := by
  induction h generalizing n with
  | nil => simp; exact .nil
  | outside _ ih => cases n with
    | zero => exact .nil
    | succ n => exact .outside (ih n)
  | left _ ih => cases n with
    | zero => exact .nil
    | succ n => exact .left (ih n)
  | right _ ih => cases n with
    | zero => exact .nil
    | succ n => exact .right (ih n)
theorem drop (h : Cut a b s) (n : Nat) : Cut (a.drop n) (b.drop n) (s.drop n) := by
  induction h generalizing n with
  | nil => simp; exact .nil
  | outside h ih => cases n with
    | zero => exact .outside h
    | succ n => exact ih n
  | left h ih => cases n with
    | zero => exact .left h
    | succ n => exact ih n
  | right h ih => cases n with
    | zero => exact .right h
    | succ n => exact ih n

theorem pop_union_le (a b : Mask) : pop (cup a b) ≤ pop a + pop b := by
  induction a generalizing b with
  | nil => simp [cup]
  | cons x a ih =>
    cases b with
    | nil => simp [cup]
    | cons y b =>
      have := ih b
      cases x <;> cases y <;> simp <;> omega

theorem of_ranks (hl : a.length = b.length) (h : pop a + pop b = pop (cup a b)) :
    Cut a b (cup a b) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [cup]; exact .nil
  | cons x a ih =>
    cases b with
    | nil => simp at hl
    | cons y b =>
      have := pop_union_le a b
      simp only [List.length_cons,Nat.succ.injEq] at hl
      cases x <;> cases y <;> simp at h
      · exact .outside (ih hl h)
      · exact .right (ih hl (by omega))
      · exact .left (ih hl (by omega))
      · omega

end Cut

abbrev Pair := Mask × Mask

def color (x y : Bool) (p : Pair) : Pair := (x::p.1,y::p.2)

def splits : Mask → List Pair
  | [] => [([],[])]
  | false::s => (splits s).map (color false false)
  | true::s => (splits s).map (color true false) ++ (splits s).map (color false true)

@[simp] theorem length_splits (s : Mask) : (splits s).length = 2^pop s := by
  induction s with
  | nil => rfl
  | cons x s ih => cases x <;> simp [splits,ih,Nat.pow_succ] <;> omega

theorem splits_pos (s : Mask) : 0 < (splits s).length := by
  rw [length_splits]; exact Nat.pow_pos (by decide)

theorem nodup_splits (s : Mask) : (splits s).Nodup := by
  induction s with
  | nil => simp [splits]
  | cons x s ih =>
    have q (x y : Bool) : ((splits s).map (color x y)).Nodup :=
      nodup_image ih (by simp [color]; grind)
    cases x
    · exact q _ _
    · exact List.nodup_append.mpr ⟨q _ _,q _ _,by simp [color]; grind⟩

theorem Cut.mem {a b s : Mask} (h : Cut a b s) : (a,b) ∈ splits s := by
  induction h with
  | nil => simp [splits]
  | outside _ ih => exact List.mem_map.mpr ⟨_,ih,rfl⟩
  | left _ ih => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,ih,rfl⟩))
  | right _ ih => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

theorem cut_of_mem {s : Mask} {p : Pair} (h : p ∈ splits s) : Cut p.1 p.2 s := by
  induction s generalizing p with
  | nil => simp [splits] at h; subst p; exact .nil
  | cons x s ih =>
    cases x
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact .outside (ih hq)
    · rcases List.mem_append.mp h with h|h <;> obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      · exact .left (ih hq)
      · exact .right (ih hq)

@[simp] theorem mem_splits {s a b : Mask} : (a,b) ∈ splits s ↔ Cut a b s :=
  ⟨fun h => cut_of_mem h,Cut.mem⟩

def rows (d : Nat) := (cube d).flatMap splits

theorem nodup_rows (d : Nat) : (rows d).Nodup := by
  apply nodup_flat (nodup_cube _) (fun _ _ => nodup_splits _)
  intro a _ b _ p ha hb
  exact (cut_of_mem ha).union_eq.symm.trans (cut_of_mem hb).union_eq

theorem mem_rows {p : Pair} {d : Nat} :
    p ∈ rows d ↔ (cup p.1 p.2).length = d ∧ Cut p.1 p.2 (cup p.1 p.2) := by
  constructor
  · intro h
    obtain ⟨s,hs,hp⟩ := List.mem_flatMap.mp h
    have q := cut_of_mem hp
    rw [q.union_eq]
    exact ⟨mem_cube.mp hs,q⟩
  · rintro ⟨hs,hc⟩
    exact List.mem_flatMap.mpr ⟨_,mem_cube.mpr hs,hc.mem⟩

theorem row_lengths {p : Pair} {d : Nat} (h : p ∈ rows d) :
    p.1.length = d ∧ p.2.length = d := by
  obtain ⟨he,hc⟩ := mem_rows.mp h
  exact ⟨hc.len.1.trans he, hc.len.2.trans he⟩

theorem cube_weight (d u v : Nat) :
    mass (cube d) (fun s => u^(d-pop s) * v^pop s) = (u+v)^d := by
  induction d with
  | zero => simp [cube,draws]
  | succ d ih =>
    rw [cube_succ,mass_append,mass_map,mass_map,Nat.pow_succ,← ih,Nat.mul_add,
      ← mass_mul_right,← mass_mul_right]
    congr 1
    · apply mass_congr
      intro s hs
      have := pop_le s
      have := mem_cube.mp hs
      rw [pop_f,show d + 1 - pop s = d - pop s + 1 by omega,Nat.pow_succ,Nat.mul_right_comm]
    · apply mass_congr
      intro s _
      rw [pop_t,Nat.add_sub_add_right,Nat.pow_succ,Nat.mul_assoc]

theorem cube_power (d v : Nat) : mass (cube d) (fun s => v^pop s) = (1+v)^d := by
  simpa using cube_weight d 1 v

@[simp] theorem length_rows (d : Nat) : (rows d).length = 3^d := by
  simp only [rows,length_bind,length_splits,cube_power]

end MSSC
