module

public import Convolution.Share.Action

@[expose] public section
set_option autoImplicit false

/-! Least images, stabilizers and an exact accounting for singular codes. -/

namespace MSSC
variable {A B I : Type}

theorem min_on {l : List A} {u : A} (hu : u ∈ l) (f : A → Nat) :
    ∃ v ∈ l, ∀ w ∈ l, f v ≤ f w := by
  induction l generalizing u with
  | nil => contradiction
  | cons a l ih =>
    by_cases h : ∃ v ∈ l, f v < f a
    · obtain ⟨v,hv,lt⟩ := h
      obtain ⟨z,hz,q⟩ := ih hv
      refine ⟨z,by simp [hz],?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact Nat.le_trans (q _ hv) (Nat.le_of_lt lt)
      · exact q _ hw
    · exact ⟨a,by simp,fun w hw => by
        rcases List.mem_cons.mp hw with rfl|hw
        · exact Nat.le_refl _
        · exact Nat.le_of_not_gt fun e => h ⟨_,hw,e⟩⟩

def leads (c : Code) (t : Nat) (p : Pair) : Bool :=
  ((cube t).filter (fun v => decide (ordinal (move c v p).1 < ordinal p.1))).isEmpty

def leaders (m t : Nat) (c : Code) := (rows m).filter (leads c t)

variable {m t : Nat} {c : Code} {p : Pair} {v w d : Mask}
theorem leads_iff : leads c t p ↔ ∀ v ∈ cube t, ordinal p.1 ≤ ordinal (move c v p).1 := by
  unfold leads
  simp [List.filter_eq_nil_iff]

theorem leader_exists (c : Code) (t : Nat) (p : Pair) :
    ∃ v ∈ cube t, leads c t (move c v p) := by
  obtain ⟨v,hv,q⟩ := min_on (zeros_mem t) (fun w => ordinal (move c w p).1)
  refine ⟨v,hv,leads_iff.mpr ?_⟩
  intro w hw
  rw [move_mul _ _ ((mem_cube.mp hw).trans (mem_cube.mp hv).symm)]
  exact q _ (bxor_mem hw hv)

theorem move_between (hc : c.length = m) (hp : p ∈ rows m)
    (hv : v ∈ cube t) (hw : w ∈ cube t) :
    move c (bxor w v) (move c v p) = move c w p := by
  rw [← move_mul c _ ((mem_cube.mp hw).trans (mem_cube.mp hv).symm),move_twice hc hp]

theorem leader_unique (hc : c.length = m) (hp : p ∈ rows m)
    (hv : v ∈ cube t) (hw : w ∈ cube t) (hl : leads c t (move c v p)) :
    leads c t (move c w p) ↔ move c w p = move c v p := by
  constructor
  · intro h
    have hvw := leads_iff.mp hl _ (bxor_mem hw hv)
    have hwv := leads_iff.mp h _ (bxor_mem hv hw)
    rw [move_between hc hp hv hw] at hvw
    rw [move_between hc hp hw hv] at hwv
    have hm := ((row_lengths (move_mem hc hp w)).1).trans
      ((row_lengths (move_mem hc hp v)).1).symm
    exact Prod.ext (ordinal_inj hm (Nat.le_antisymm hwv hvw)) rfl
  · intro he; rw [he]; exact hl

theorem leader_count (hc : c.length = m) (hp : p ∈ rows m) (t : Nat) :
    mass (cube t) (fun w => hit (leads c t (move c w p))) =
      mass (cube t) (fun w => hit (move c w p = p)) := by
  obtain ⟨v,hv,h⟩ := leader_exists c t p
  rw [← mass_perm (bxor_perm hv) (fun w => hit (leads c t (move c w p))),mass_map]
  apply mass_congr
  intro w hw
  have he : move c v (move c w p) = move c v p ↔ move c w p = p := by
    constructor
    · intro e
      rw [← move_twice hc (move_mem hc hp w) v,e,move_twice hc hp]
    · intro e; rw [e]
  simp only [hit, leader_unique hc hp hv (bxor_mem hv hw) h]
  simp only [
    ← move_mul c _ ((mem_cube.mp hv).trans (mem_cube.mp hw).symm), he]

theorem mass_rows_succ (m : Nat) (f : Pair → Nat) :
    mass (rows (m+1)) f = mass (rows m) (fun p =>
      f (color false false p) + (f (color true false p) + f (color false true p))) := by
  simp [rows,cube_succ,splits,mass_add]

theorem total_rows_succ (m : Nat) (f : Pair → Int) :
    total (rows (m+1)) f = total (rows m) (fun p =>
      f (color false false p) + (f (color true false p) + f (color false true p))) := by
  simp [rows,cube_succ,splits,total_add]

theorem rows_zero : rows 0 = [([],[])] := rfl

theorem fixed_count (hd : d.length = m) :
    mass (rows m) (fun p => hit (flip d p = p)) = 3^(m-pop d) := by
  subst m
  induction d with
  | nil => simp [rows_zero,flip,bxor,diff]
  | cons z d ih =>
    rw [List.length_cons,mass_rows_succ]
    have h := pop_le d
    cases z
    · simp only [color,flip_cons,Bool.false_and,Bool.xor_false,Prod.mk.injEq,
        List.cons.injEq,true_and,pop_f]
      rw [show d.length + 1 - pop d = d.length - pop d + 1 by omega,Nat.pow_succ,← ih]
      simp [mass_add,Prod.ext_iff,flip_fst]; omega
    · simp [color,flip_cons,Prod.ext_iff] at ih ⊢
      exact ih

/-- Every address preserves the prescribed right rank. -/
def broad (p : Nat) (r : Pair) := decide (pop r.2 = p)
def useful (m p : Nat) := (rows m).filter (broad p)
def selected (m p t : Nat) (c : Code) := (leaders m t c).filter (broad p)

theorem selection (m p t : Nat) (c : Code) :
    selected m p t c = (useful m p).filter (leads c t) := by
  simp only [selected,useful,leaders,List.filter_filter]
  simp [Bool.and_comm]

theorem useful_perm (hc : c.length = m) (p : Nat) (v : Mask) :
    ((useful m p).map (move c v)).Perm (useful m p) := by
  have he := (move_perm hc v).filter (broad p)
  rw [List.filter_map] at he
  exact he

/-- Double count addresses leading to a selected representative. -/
theorem selected_count (hc : c.length = m) (p t : Nat) :
    2^t * (selected m p t c).length =
      mass (cube t) (fun v => mass (useful m p) (fun r => hit (move c v r = r))) := by
  calc
    _ = mass (cube t) (fun v => mass (useful m p) (fun r => hit (leads c t (move c v r)))) := by
      have h (v : Mask) :
          mass (useful m p) (fun r => hit (leads c t (move c v r))) = (selected m p t c).length := by
        rw [← mass_map (useful m p) (move c v) (fun r => hit (leads c t r)),
          mass_perm (useful_perm hc p v),selection]
        have he := mass_filter (useful m p) (leads c t) (fun _ => 1)
        simpa only [mass_const,Nat.mul_one,hit] using he.symm
      simp only [h,mass_const,length_cube]
    _ = _ := by
      rw [mass_swap,mass_swap (cube t)]
      exact mass_congr fun r hr => leader_count hc (List.mem_filter.mp hr).1 _

theorem useful_fixed (hd : d.length = m) (p : Nat) :
    mass (useful m p) (fun a => hit (flip d a = a)) ≤ 3^(m-pop d) := by
  rw [useful,mass_filter,← fixed_count hd]
  apply mass_le
  intro a _
  split <;> simp

end MSSC
