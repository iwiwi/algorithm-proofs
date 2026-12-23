module

public import Convolution.Heavy.Ratings

@[expose] public section
set_option autoImplicit false

/-! Choose the first passing candidate. Once one passes, the loop
skips all later ratings in the row. -/

namespace MSSC.Heavy
variable {A : Type} {v : A → Int} {l : List A} {w j : Nat} {m : Int}

def tried (l : List A) (f : A → Bool) (j : Nat) := ((l.take j).filter f).take 1

def winner (l : List A) (f : A → Bool) (d : A) :=
  (tried l f l.length).headD (l.headD d)

def center (w : Nat) (l : List A) (v : A → Int) (d : A) :=
  v (winner l (pass w l v) d)

theorem tried_empty {f : A → Bool} :
    tried l f j = [] ↔ ∀ a ∈ l.take j, f a ≠ true := by
  simp [tried,List.filter_eq_nil_iff]

theorem tried_step {f : A → Bool} (h : j < l.length) :
    tried l f (j+1) = if (tried l f j).isEmpty then
        (if f l[j] then [l[j]] else []) else tried l f j := by
  rw [tried,List.take_succ_eq_append_getElem h,List.filter_append,tried]
  cases (l.take j).filter f <;> cases eq : f l[j] <;> simp [eq]

theorem first_ok {f : A → Bool} (h : 0 < l.length) (d : A) :
    winner l f d ∈ l ∧ ((∃ a ∈ l, f a=true) → f (winner l f d) = true) := by
  have head {r : List A} (hr : 0 < r.length) (u : A) : r.headD u ∈ r := by
    cases r with
    | nil => contradiction
    | cons a r => exact List.mem_cons_self ..
  unfold winner
  by_cases e : tried l f l.length = []
  · rw [e]
    refine ⟨head h d,?_⟩
    rintro ⟨a,ha,hf⟩
    exact False.elim ((tried_empty.mp e a (by simpa using ha)) hf)
  · have ht := head (List.length_pos_iff.mpr e) (l.headD d)
    have k := List.mem_filter.mp (List.mem_of_mem_take ht)
    exact ⟨List.mem_of_mem_take k.1,fun _ => k.2⟩

theorem passes {a : A} (h : 2*losses l v m ≤ l.length) (g : good m (v a)) (w : Nat) :
    pass w l v a = true := by
  have := lower g w l v
  exact decide_eq_true (by omega)

theorem attempted (h : j ≤ l.length) (e : tried l (pass w l v) j = []) (m : Int) :
    j ≤ 2*losses l v m := by
  by_cases a : 2*losses l v m ≤ l.length
  · have t : losses (l.take j) v m = j := by
      have hh (u) (hu : u ∈ l.take j) : good m (v u) = false :=
        Bool.eq_false_iff.mpr fun g => tried_empty.mp e _ hu (passes a g w)
      unfold losses
      rw [mass_congr (g:=fun _ => 1) (fun _ he => hit_yes (hh _ he)),
        mass_const,List.length_take,Nat.min_eq_left h,Nat.mul_one]
    have ht : losses (l.take j) v m + losses (l.drop j) v m = losses l v m := by
      unfold losses; rw [← mass_append,List.take_append_drop]
    omega
  · omega

theorem central (h : (keys w).length ≤ l.length)
    (hl : 16*losses l v m < l.length) (hm : m.natAbs ≤ 2^(w+2))
    (hb : ∀ a ∈ l, (v a).natAbs ≤ 2^(w+2)) (d : A) :
    close m (center w l v d) := by
  have hx : ∃ a ∈ l, pass w l v a = true := by
    apply Classical.byContradiction; intro e
    have he : tried l (pass w l v) l.length = [] := by
      apply tried_empty.mpr
      intro a ha hv
      exact e ⟨a,List.mem_of_mem_take ha,hv⟩
    have := attempted (Nat.le_refl _) he m
    omega
  have g := first_ok (f:=pass w l v) (show 0 < l.length by omega) d
  have ht : l.length ≤ 2*rating w l v (center w l v d) := of_decide_eq_true (g.2 hx)
  by_cases e : close m (center w l v d)
  · exact e
  · have := upper e hm (hb _ g.1) l v
    have := spread h
    omega

end MSSC.Heavy
