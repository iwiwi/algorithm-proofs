module

public import Convolution.Masks

@[expose] public section
set_option autoImplicit false

/-! Lexicographic order of membership vectors is the usual order
of integer masks when the first coordinate is the most significant. -/

namespace MSSC

/-- Integer index of a list of Boolean coordinates. -/
def index : Mask → Nat
  | [] => 0
  | x::a => 2^a.length * x.toNat + index a

theorem index_lt (s : Mask) : index s < 2^s.length := by
  induction s with
  | nil => decide
  | cons x s ih =>
    cases x <;> simp [index,Nat.pow_succ] <;> omega

theorem index_surjective (n j : Nat) (hj : j < 2^n) :
    ∃ s : Mask, s.length = n ∧ index s = j := by
  induction n generalizing j with
  | zero =>
    simp at hj
    exact ⟨[],rfl,hj.symm⟩
  | succ n ih =>
    rw [Nat.pow_succ] at hj
    by_cases h : j < 2^n
    · obtain ⟨s,hs,ht⟩ := ih j h
      exact ⟨false::s,by simp [hs],by simp [index,ht]⟩
    · obtain ⟨s,hs,ht⟩ := ih (j-2^n) (by omega)
      exact ⟨true::s,by simp [hs],by simp [index,hs,ht]; omega⟩

theorem get_cube (s : Mask) : (cube s.length)[index s]? = some s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    simp only [List.length_cons,cube_succ,List.getElem?_append,List.length_map,
      length_cube,List.getElem?_map,index]
    have hi := index_lt s
    cases x
    · simp only [Bool.toNat_false, Nat.mul_zero, Nat.zero_add, hi, ite_true, ih]; rfl
    · simp [ih]

theorem get_encode (f : Table) {s : Mask} {n : Nat} (h : s.length = n) :
    (encode n f).getD (index s) 0 = f s := by
  subst n
  change ((cube s.length).map f).getD (index s) 0 = f s
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,get_cube]
  rfl

theorem index_cons_and {a s : Mask} (h : a.length = s.length) (x y : Bool) :
    (index (x::a) &&& index (y::s)) = index (x::a) ↔
      (x && y) = x ∧ (index a &&& index s) = index a := by
  have ha := index_lt a
  rw [h] at ha
  have hs := index_lt s
  simp only [index,h]
  constructor
  · intro e
    constructor
    · have t := congrArg (fun z : Nat => z.testBit s.length) e
      simp only [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ ha,
        Nat.testBit_two_pow_mul_add _ hs,Nat.lt_irrefl,ite_false,Nat.sub_self] at t
      cases x <;> cases y <;> first | rfl | contradiction
    · have t := congrArg (fun z : Nat => z % 2^s.length) e
      simpa only [Nat.and_mod_two_pow,Nat.mul_add_mod,
        Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hs] using t
  · rintro ⟨u,v⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ ha,Nat.testBit_two_pow_mul_add _ hs]
    split
    · rw [← Nat.testBit_and,v]
    · cases x <;> cases y <;> simp_all

theorem Cut.index_spec {a b s : Mask} (h : Cut a b s) :
    (index a &&& index s) = index a ∧ index a + index b = index s := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | outside h ih =>
    exact ⟨(index_cons_and h.len.1 ..).mpr ⟨rfl,ih.1⟩,by simp [index,ih.2]⟩
  | left h ih =>
    exact ⟨(index_cons_and h.len.1 ..).mpr ⟨rfl,ih.1⟩,
      by simp [index,h.len.1,Nat.add_assoc,ih.2]⟩
  | right h ih =>
    exact ⟨(index_cons_and h.len.1 ..).mpr ⟨rfl,ih.1⟩,
      by simp [index,h.len.2]; omega⟩

theorem cut_of_and {a s : Mask} (h : a.length = s.length)
    (e : (index a &&& index s) = index a) : ∃ b, Cut a b s := by
  induction a generalizing s with
  | nil =>
    cases s
    · exact ⟨[],.nil⟩
    simp at h
  | cons x a ih =>
    cases s with
    | nil => simp at h
    | cons y s =>
      have hl := Nat.succ.inj h
      obtain ⟨u,v⟩ := (index_cons_and hl x y).mp e
      obtain ⟨b,hb⟩ := ih hl v
      cases x <;> cases y
      · exact ⟨_,.outside hb⟩
      · exact ⟨_,.right hb⟩
      · contradiction
      · exact ⟨_,.left hb⟩

end MSSC
