module

public import Convolution.Semantics
public import Convolution.Space

@[expose] public section
set_option autoImplicit false

namespace MSSC

theorem Traffic.push_eq {p x l t s f} (h : Traffic p x l t s)
    (hf : t ≤ f) (add : Bool) (a : Datum) :
    push add f p x a = some (l.foldr (Datum.insert add) a) := by
  induction h generalizing f a with
  | nil => cases f with
    | zero => omega
    | succ f => rfl
  | send h _ _ _ =>
    cases f with
    | zero => omega
    | succ f => simp [push,h.computes (b := f) (by omega)]
  | prep h _ _ _ _ ih =>
    cases f with
    | zero => omega
    | succ f => simp [push,h.computes (b := f) (by omega), ih (f := f) (by omega)]
  | cons _ _ _ _ h g =>
    cases f with
    | zero => omega
    | succ f => simp [push,g (f := f) (by omega), h (f := f) (by omega),List.foldr_append]

namespace Allowance
variable {v v' : Nat} {p : Schedule} {x y z : Datum} {a b : Nat}

theorem relax (h : Allowance v p x y a) (hv : v ≤ v') : Allowance v' p x y a := by
  induction h with
  | localRun h g => exact .localRun h g
  | gather h e w u t s => exact .gather h e w u (Nat.le_trans t
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hv))) s
  | pair _ _ h f g => exact .pair (f hv) (g hv) h
  | seq _ _ h f g => exact .seq (f hv) (g hv) h
  | yes _ h f => exact .yes (f hv) h
  | no _ h f => exact .no (f hv) h
  | empty h => exact .empty h
  | each _ _ h f g => exact .each (f hv) (g hv) h
  | serial e h w c t _ => exact .serial e h w (Nat.le_trans c
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hv))) t
  | zero h => exact .zero h
  | loop _ _ h f g => exact .loop (f hv) (g hv) h
  | pad _ h f => exact .pad (f hv) h

theorem split {i j c : Nat} (h : i+j+c ≤ a) (hc : 0 < c) (ha : (v+1)*a ≤ b) :
    (v+1)*i < b ∧ (v+1)*j < b := by
  have he := Nat.le_trans (Nat.mul_le_mul_left (v+1) h) ha
  rw [Nat.mul_add,Nat.mul_add] at he
  have : 0 < (v+1)*c := Nat.mul_pos (Nat.succ_pos v) hc
  omega

theorem serial_eval {u a w : Nat} {l r : List Datum}
    (len : r.length = l.length)
    (run : ∀ y z, (y,z) ∈ l.zip r → ∀ f, (u+1)*a ≤ f →
      dispatch f p (.pair x y) = some z)
    (hf : l.length*((u+1)*a + w + 1)+1 ≤ b) :
    dispatch b (.serial p) (.pair x (.store l)) = some (.store r) := by
  induction l generalizing r b with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at len
    subst r
    cases b with
    | zero => omega
    | succ b => rfl
  | cons y l ih =>
    cases r with
    | nil => simp at len
    | cons z r =>
      rw [List.length_cons,Nat.succ_mul] at hf
      have g := run y z (by simp)
      cases b with
      | zero => omega
      | succ b =>
        have tail := ih (r := r) (b := b) (by simpa using len)
          (fun y' z' h => run y' z' (by simp [h])) (by omega)
        simp only [Datum.store,dispatch,g b (by omega),tail]
        rfl

theorem evaluates (h : Allowance v p x y a) (ha : (v+1)*a ≤ b) :
    dispatch b p x = some y := by
  induction h generalizing b with
  | localRun h _ =>
    have k := h.computes (b := b) (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) ha)
    cases b with
    | zero => exact k
    | succ b => exact k
  | gather h _ _ _ _ _ =>
    cases b with
    | zero => omega
    | succ b => simp [dispatch,h.push_eq (f := b) (by omega),Datum.build]
  | empty _ | zero _ =>
    cases b with
    | zero => have := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) ha; omega
    | succ b => rfl
  | yes _ h ih | no _ h ih =>
    have he := Nat.le_trans (Nat.mul_le_mul_left _ h) ha
    rw [Nat.mul_add,Nat.mul_one] at he
    cases b with
    | zero => omega
    | succ b => exact ih (by omega)
  | pair _ _ h g f | seq _ _ h g f | each _ _ h g f | loop _ _ h g f =>
    obtain ⟨he,hf⟩ := split h (by first | exact Nat.succ_pos _ | (unfold bits; omega)) ha
    cases b with
    | zero => omega
    | succ b => simp [dispatch, f (b := b) (by omega), g (b := b) (by omega)]
  | serial len _ _ h _ ih =>
    exact serial_eval len (fun y z h' f => ih y z h' (b := f)) (Nat.le_trans h ha)
  | pad _ h ih => exact ih (Nat.le_trans (Nat.mul_le_mul_left _ h) ha)

theorem unique (h : Allowance v p x y a) (g : Allowance v' p x z b) : y = z :=
  Option.some.inj ((h.evaluates (Nat.le_max_left _ _)).symm.trans (g.evaluates (Nat.le_max_right _ _)))

end Allowance
end MSSC
